import Kit

/-!
# The OTC desk, on chain

The program the model in `Otc/Model.lean` describes, written in lean-svm's subset of Lean and compiled to sBPF.
Four instructions, chosen by the first byte of the instruction data:

* 0 `make`: `[0, bump, flags, _×5, amount u64, price u64, expiry u64, taker 32]` (64 bytes).
  `flags`: bit 0 = the offer expires, bit 1 = the offer is private to `taker`.
  Accounts: seller (S, W), offer (S, W), authority, mint, seller's token account (W), vault (W), token program.
* 1 `take`: `[1, _×7, qty u64, maxPay u64]` (24 bytes).
  Accounts: buyer (S, W), offer (W), seller (W), authority, mint, vault (W), buyer's token account (W),
  fee box (W), token program, System program.
* 2 `cancel`: `[2]`.
  Accounts: seller (S, W), offer (W), authority, mint, vault (W), seller's token account (W), token program.
* 3 `sweep`: `[3]`. Accounts: fee box (W), fee wallet (W).

No account may appear twice in one instruction.

## Accounts

* **Offer** (168 bytes, owned by this program). The seller creates it in the same transaction as `make`, at a
  fresh keypair that must sign `make`, so nobody else can create or claim an account there first.
* **Authority**: the program address `["offr", offer, bump]`. It owns the vault and signs for it.
* **Vault**: a token account of the mint, owned by the authority. The seller's transaction creates it (for
  example as the authority's associated token account). `make` checks it is owned by the authority, with no
  delegate and no close authority, and proves the authority can sign for it, by a
  signed transfer of 0 tokens from the vault to itself, so a wrong bump can never lock the tokens in.
* **Fee box**: an account owned by this program at the fixed address `FEE_BOX`, created once at deploy with no
  data. Fees go into it; only `sweep` takes lamports out, and only to `FEE_WALLET`.

Offer layout:

    [0] status (0 empty, 1 open)  [1] bump  [2] decimals  [3] token program (0 SPL Token, 1 Token-2022)
    [4] expires  [5] private
    [8..40] seller  [40..72] mint  [72..104] vault  [104..136] taker
    [136..144] amount  [144..152] price  [152..160] sold  [160..168] expiry (unix seconds)
-/

open LeanSVM LeanSVM.Math LeanSVM.CPI Kit

namespace Program

/-! ## Settings fixed at deploy

MAINNET VALUES: `FEE_BOX` is 4nM4u1b9sRz7RYNEcgcYhGpGZ1P8N8TjQtPZXusYKARd and `FEE_WALLET` is
7NJEQpGyq6W7bSN1G21tCncvqwjEhQjvpVa6WseuQhn8. The devnet build used RZ3yF32zuaYMJiCYyTFxzxwG7EztTKc8RyrHBgFuKbt
and 6hy4x7KSJEAEhwTU4dMCfhdGLHnxac4fE56puqevuEXZ. Each address is four little-endian 64-bit words. The model's
proofs hold for any fee up to `CAP_BPS`; `fee_le_cap` below checks the constant against it. -/

/-- The fee, in basis points of what the seller receives (0.5%). -/
abbrev FEE_BPS : UInt64 := 50
/-- The cap the fee can never pass: 1%. -/
abbrev CAP_BPS : UInt64 := 100

theorem fee_le_cap : FEE_BPS.toNat ≤ CAP_BPS.toNat := by decide

abbrev FEE_BOX0 : UInt64 := 0x1e56ad3a21e33038
abbrev FEE_BOX1 : UInt64 := 0x5ace1577baecbc7e
abbrev FEE_BOX2 : UInt64 := 0x240f16ea883040bc
abbrev FEE_BOX3 : UInt64 := 0xd840924e321cff3f
abbrev FEE_WALLET0 : UInt64 := 0xd438d07a4ccd9a5e
abbrev FEE_WALLET1 : UInt64 := 0x834323a146dd7b64
abbrev FEE_WALLET2 : UInt64 := 0x372a2467e8a4db87
abbrev FEE_WALLET3 : UInt64 := 0xd1b8995305a90d13

/-! ## Layout and errors -/

abbrev oStatus : UInt64 := 0
abbrev oBump : UInt64 := 1
abbrev oDecimals : UInt64 := 2
abbrev oTokProg : UInt64 := 3
abbrev oExpires : UInt64 := 4
abbrev oPrivate : UInt64 := 5
abbrev oSeller : UInt64 := 8
abbrev oMint : UInt64 := 40
abbrev oVault : UInt64 := 72
abbrev oTaker : UInt64 := 104
abbrev oAmount : UInt64 := 136
abbrev oPrice : UInt64 := 144
abbrev oSold : UInt64 := 152
abbrev oExpiry : UInt64 := 160
abbrev oSize : UInt64 := 168

/-- The authority's seed tag, "offr" as a little-endian u32. -/
abbrev tagOffr : UInt32 := 0x7266666f

abbrev errNotOpen : UInt64 := Err.custom 1       -- no open offer at this account
abbrev errWrongAccount : UInt64 := Err.custom 2  -- an account isn't the one the offer names
abbrev errBadMint : UInt64 := Err.custom 3       -- a mint the desk refuses
abbrev errZero : UInt64 := Err.custom 4          -- a zero amount, price or quantity
abbrev errNotTaker : UInt64 := Err.custom 5      -- a private offer, and this isn't its taker
abbrev errExpired : UInt64 := Err.custom 6
abbrev errTooMuch : UInt64 := Err.custom 7       -- more than is left
abbrev errPriceAboveMax : UInt64 := Err.custom 8 -- the take would cost more than the buyer's maximum
abbrev errBadVault : UInt64 := Err.custom 9
abbrev errFeeBox : UInt64 := Err.custom 10

/-! ## Helpers -/

/-- Is the key at `p` the four little-endian words `w0..w3`? -/
@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- The next account in the input, which must not repeat an earlier one. -/
@[inline] def next (acc : AccountView) : SolanaM AccountView := do
  let a ← AccountView.nextCursor acc
  AccountView.requireNonDup a
  return a

/-- The clock's unix time (seconds). -/
@[noinline] def nowUnix : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  loadU64 buf 32

/-- An open offer owned by this program. -/
@[noinline] def checkOffer (o : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable o) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr o) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen o) == oSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 o oStatus) == 1) errNotOpen

/-- The token program the offer was made with: 0 SPL Token, 1 Token-2022. -/
@[noinline] def tokProgCode (tokProg : AccountView) : SolanaM UInt8 := do
  let k := AccountView.keyPtr tokProg
  if (← keyIs k TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3) then
    return 0
  else if (← keyIs k TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3) then
    return 1
  else
    SolanaM.fail Err.incorrectProgramId

/-- The accounts a take or cancel names must be the offer's: seller, mint, vault and token program. -/
@[noinline] def checkNamed (o seller mint vault tokProg : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr o
  SolanaM.require (← pubkeyEq (d + oSeller) (AccountView.keyPtr seller)) errWrongAccount
  SolanaM.require (← pubkeyEq (d + oMint) (AccountView.keyPtr mint)) errWrongAccount
  SolanaM.require (← pubkeyEq (d + oVault) (AccountView.keyPtr vault)) errWrongAccount
  SolanaM.require ((← tokProgCode tokProg) == (← AccountView.readDataU8 o oTokProg)) errWrongAccount

/-! ## Mints the desk accepts

A mint must be initialized, owned by the token program named, have no freeze authority (which could freeze
the vault and block a cancel), and, for Token-2022, list only extensions that can't move, hide or freeze
tokens or change the amounts a transfer moves. Accepted: mint close authority (3, only once the supply is 0,
and the vault holds some), metadata pointer and metadata (18, 19), group pointer, group, member pointer and
member (20 to 23). Everything else is refused, including extensions added to Token-2022 later. Up to eight
extensions are read. -/

@[noinline] def extStep (mint : AccountView) (cur len : UInt64) : SolanaM UInt64 := do
  if len < cur + 4 then
    return len
  else
    let lo ← AccountView.readDataU8 mint cur
    let hi ← AccountView.readDataU8 mint (cur + 1)
    let l0 ← AccountView.readDataU8 mint (cur + 2)
    let l1 ← AccountView.readDataU8 mint (cur + 3)
    if lo == 0 && hi == 0 then
      return len
    else
      SolanaM.require (hi == 0 && (lo == 3 || (18 ≤ lo && lo ≤ 23))) errBadMint
      return cur + 4 + l0.toUInt64 + l1.toUInt64 * 256

@[noinline] def checkMint (mint tokProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) errBadMint
  let len ← AccountView.dataLen mint
  SolanaM.require (len ≥ 82) errBadMint
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) errBadMint
  SolanaM.require ((← AccountView.readDataU32 mint 46) == 0) errBadMint
  if len > 82 then
    SolanaM.require (len ≥ 166 && len ≤ 65536) errBadMint
    SolanaM.require ((← AccountView.readDataU8 mint 165) == 1) errBadMint
    let c1 ← extStep mint 166 len
    let c2 ← extStep mint c1 len
    let c3 ← extStep mint c2 len
    let c4 ← extStep mint c3 len
    let c5 ← extStep mint c4 len
    let c6 ← extStep mint c5 len
    let c7 ← extStep mint c6 len
    let c8 ← extStep mint c7 len
    SolanaM.require (c8 ≥ len) errBadMint

/-! ## Closing the vault

SPL Token's `CloseAccount` (opcode 9): `[account (W), destination (W), owner (S)]`, signed with the
authority's seeds. Written as lean-svm writes its own calls (`CPI.lean`). -/

@[noinline] def closeVaultSigned (tokProg vault dest auth : AccountView) (offerKey : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 352
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let seedBuf := buf + 264
  let seedsArr := buf + 272
  let signers := buf + 320
  storeU8 data 0 9
  writeMeta metas vault 1 0
  writeMeta (metas + 16) dest 1 0
  writeMeta (metas + 32) auth 0 1
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) dest
  writeAccountInfo (infos + 112) auth
  storeU32 seedBuf 0 tagOffr
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 offerKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signers 0 seedsArr
  storeU64 signers 8 3
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 1
  let rc ← sysInvokeSignedC buf infos 3 signers 1
  SolanaM.require (rc == 0) rc

/-! ## Instructions -/

/-- `make`: lock `amount` tokens in the vault at a price of `price` lamports for all of them. -/
@[noinline] def make (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 64) Err.invalidInstructionData
  let seller := a0
  let offer ← next seller
  let auth ← next offer
  let mint ← next auth
  let sellerTok ← next mint
  let vault ← next sellerTok
  let tokProg ← next vault
  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  -- the offer: a fresh account, created for this program in this transaction, signed by its keypair
  SolanaM.require (← AccountView.isSigner offer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable offer) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr offer) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen offer) == oSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 offer oStatus) == 0) Err.accountAlreadyInitialized
  let code ← tokProgCode tokProg
  checkMint mint tokProg
  -- the vault: a token account of the token program, not wrapped SOL
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokProg)) errBadVault
  SolanaM.require ((← AccountView.dataLen vault) ≥ 165) errBadVault
  SolanaM.require ((← AccountView.readDataU32 vault 109) == 0) errBadVault
  -- owned by the authority itself, with no delegate and no close authority: nobody but the program can move
  -- or close it (a delegate could also sign the empty transfer below, so that alone doesn't prove ownership)
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr auth)) errBadVault
  SolanaM.require ((← AccountView.readDataU32 vault 72) == 0) errBadVault
  SolanaM.require ((← AccountView.readDataU32 vault 129) == 0) errBadVault
  let bump ← loadU8 ix 1
  let flags := (← loadU8 ix 2).toUInt64
  let expires : UInt8 := if flags &&& 1 == 1 then 1 else 0
  let priv : UInt8 := if (flags >>> 1) &&& 1 == 1 then 1 else 0
  let amount ← loadU64 ix 8
  let price ← loadU64 ix 16
  let expiry ← loadU64 ix 24
  SolanaM.require (amount > 0 && price > 0) errZero
  let decimals ← AccountView.readDataU8 mint 44
  -- the tokens, from the seller to the vault (the token program checks the mint, both accounts and the seller)
  tokenTransferChecked tokProg sellerTok mint vault seller amount decimals
  -- the authority can sign for the vault: a signed transfer of nothing from the vault to itself
  tokenTransferCheckedSigned tokProg vault mint vault auth 0 decimals tagOffr (AccountView.keyPtr offer) bump
  let d := AccountView.dataPtr offer
  zeroWords d 0 (oSize >>> 3)
  AccountView.writeDataU8 offer oStatus 1
  AccountView.writeDataU8 offer oBump bump
  AccountView.writeDataU8 offer oDecimals decimals
  AccountView.writeDataU8 offer oTokProg code
  AccountView.writeDataU8 offer oExpires expires
  AccountView.writeDataU8 offer oPrivate priv
  pubkeyCopy (d + oSeller) (AccountView.keyPtr seller)
  pubkeyCopy (d + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (d + oVault) (AccountView.keyPtr vault)
  if priv == 1 then
    pubkeyCopy (d + oTaker) (ix + 32)
  AccountView.writeDataU64 offer oAmount amount
  AccountView.writeDataU64 offer oPrice price
  AccountView.writeDataU64 offer oSold 0
  AccountView.writeDataU64 offer oExpiry (if expires == 1 then expiry else 0)

/-- What `qty` tokens cost: `⌈qty × price / amount⌉` (the model's `cost`). -/
@[inline] def costOf (qty price amount : UInt64) : SolanaM UInt64 := mulDiv64Ceil qty price amount

/-- The fee on `c`: `⌊c × FEE_BPS / 10000⌋` (the model's `fee`). -/
@[inline] def feeOf (c : UInt64) : SolanaM UInt64 := mulDiv64 c FEE_BPS 10000

/-- A private offer (`priv = 1`) may be taken only by its taker. `Link.takerOk_agrees`: the model's `mayTake`. -/
@[inline] def takerOk (priv : UInt8) (isTaker : Bool) : Bool := priv != 1 || isTaker

/-- An offer that expires (`expires = 1`) may be taken only strictly before its expiry. `Link.liveOk_agrees`:
the model's `live`. -/
@[inline] def liveOk (expires : UInt8) (now expiry : UInt64) : Bool := expires != 1 || now < expiry

/-- A take's price check, on the offer's numbers: at least one token, no more than are left, and the price
plus the fee within the buyer's maximum (with no wrap-around). Returns what the seller gets.
`Link.quote_agrees` proves it is the model's check and the model's price. -/
@[noinline] def quote (qty maxPay amount price sold : UInt64) : SolanaM UInt64 := do
  SolanaM.require (qty > 0) errZero
  SolanaM.require (sold ≤ amount && qty ≤ amount - sold) errTooMuch
  let c ← costOf qty price amount
  let f ← feeOf c
  SolanaM.require (c + f ≥ c && c + f ≤ maxPay) errPriceAboveMax
  return c

/-- Every check of a take, before anything moves. All reads come first, then the clock (only for an offer that
expires) and the price check, which use the stack. Returns what the seller gets. Writes nothing to any account. -/
@[noinline] def takeCheck (buyer offer seller mint vault feeBox tokProg sysProg : AccountView) (progId ix : Ptr) :
    SolanaM UInt64 := do
  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  checkOffer offer progId
  checkNamed offer seller mint vault tokProg
  checkSystemProg sysProg
  SolanaM.require (← keyIs (AccountView.keyPtr feeBox) FEE_BOX0 FEE_BOX1 FEE_BOX2 FEE_BOX3) errFeeBox
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feeBox) progId) errFeeBox
  -- a private offer: only its taker (`takerOk` passes any buyer of an offer that isn't private)
  let priv ← AccountView.readDataU8 offer oPrivate
  let isTaker ← pubkeyEq (AccountView.dataPtr offer + oTaker) (AccountView.keyPtr buyer)
  SolanaM.require (takerOk priv isTaker) errNotTaker
  let qty ← loadU64 ix 8
  let maxPay ← loadU64 ix 16
  let amount ← AccountView.readDataU64 offer oAmount
  let price ← AccountView.readDataU64 offer oPrice
  let sold ← AccountView.readDataU64 offer oSold
  let expires ← AccountView.readDataU8 offer oExpires
  let expiry ← AccountView.readDataU64 offer oExpiry
  -- an offer that expires: only before its expiry
  if expires == 1 then
    let now ← nowUnix
    SolanaM.require (liveOk expires now expiry) errExpired
  quote qty maxPay amount price sold

/-- A take, once its accounts are found: the checks, then the SOL to the seller and the fee box, then the tokens
out of the vault, then the offer's count of sold tokens. -/
@[noinline] def takeWith (buyer offer seller auth mint vault buyerTok feeBox tokProg sysProg : AccountView)
    (progId ix : Ptr) : SolanaM Unit := do
  let c ← takeCheck buyer offer seller mint vault feeBox tokProg sysProg progId ix
  let f ← feeOf c
  let qty ← loadU64 ix 8
  let sold ← AccountView.readDataU64 offer oSold
  let bump ← AccountView.readDataU8 offer oBump
  let decimals ← AccountView.readDataU8 offer oDecimals
  -- the SOL: the price to the seller, the fee to the fee box
  systemTransfer sysProg buyer seller c
  systemTransfer sysProg buyer feeBox f
  -- the tokens, out of the vault, signed by the authority
  tokenTransferCheckedSigned tokProg vault mint buyerTok auth qty decimals tagOffr (AccountView.keyPtr offer) bump
  AccountView.writeDataU64 offer oSold (sold + qty)

/-- `take`: buy `qty` tokens, paying at most `maxPay` lamports in all. -/
@[noinline] def take (a0 : AccountView) (progId ix : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 24) Err.invalidInstructionData
  let buyer := a0
  let offer ← next buyer
  let seller ← next offer
  let auth ← next seller
  let mint ← next auth
  let vault ← next mint
  let buyerTok ← next vault
  let feeBox ← next buyerTok
  let tokProg ← next feeBox
  let sysProg ← next tokProg
  takeWith buyer offer seller auth mint vault buyerTok feeBox tokProg sysProg progId ix

/-- A cancel, once its accounts are found. -/
@[noinline] def cancelWith (seller offer auth mint vault sellerTok tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  checkOffer offer progId
  checkNamed offer seller mint vault tokProg
  let bump ← AccountView.readDataU8 offer oBump
  let decimals ← AccountView.readDataU8 offer oDecimals
  -- the whole vault, tokens sent to it included, back to the seller
  let bal ← AccountView.readDataU64 vault 64
  if bal > 0 then
    tokenTransferCheckedSigned tokProg vault mint sellerTok auth bal decimals tagOffr (AccountView.keyPtr offer) bump
  -- the vault closes; its lamports go to the seller
  closeVaultSigned tokProg vault seller auth (AccountView.keyPtr offer) bump
  -- the offer closes: its data is zeroed and its lamports go to the seller
  zeroWords (AccountView.dataPtr offer) 0 (oSize >>> 3)
  moveLamports offer seller (← AccountView.lamports offer)

/-- `cancel`: the seller takes back everything in the vault and the offer's lamports; the offer closes. -/
@[noinline] def cancel (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let seller := a0
  let offer ← next seller
  let auth ← next offer
  let mint ← next auth
  let vault ← next mint
  let sellerTok ← next vault
  let tokProg ← next sellerTok
  cancelWith seller offer auth mint vault sellerTok tokProg progId

/-- `sweep(amount)`: `amount` lamports go from the fee box to the fee wallet. Anyone may call it. The program
never empties the fee box; Solana's rent rule refuses a sweep that would leave it below its rent. So the program
needs no rent constant, and no change in Solana's rent can ever block a sweep. -/
@[noinline] def sweep (a0 : AccountView) (progId ix : Ptr) : SolanaM Unit := do
  let feeBox := a0
  let feeWallet ← next feeBox
  SolanaM.require (← keyIs (AccountView.keyPtr feeBox) FEE_BOX0 FEE_BOX1 FEE_BOX2 FEE_BOX3) errFeeBox
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feeBox) progId) errFeeBox
  SolanaM.require ((← AccountView.dataLen feeBox) == 0) errFeeBox
  SolanaM.require (← AccountView.isWritable feeBox) Err.invalidAccountData
  SolanaM.require (← keyIs (AccountView.keyPtr feeWallet) FEE_WALLET0 FEE_WALLET1 FEE_WALLET2 FEE_WALLET3)
    errWrongAccount
  let amount ← loadU64 ix 8
  let bal ← AccountView.lamports feeBox
  SolanaM.require (amount < bal) errTooMuch
  moveLamports feeBox feeWallet amount

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n == 7) Err.notEnoughAccountKeys
    make a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n == 10) Err.notEnoughAccountKeys
    take a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n == 7 && ix.len == 1) Err.notEnoughAccountKeys
    cancel a0 progId
  else if op == 3 then
    SolanaM.require (n == 2 && ix.len == 16) Err.notEnoughAccountKeys
    sweep a0 progId ix.ptr
  else
    SolanaM.fail Err.invalidInstructionData

end Program
