/-!
# A model of the OTC desk

A seller locks tokens of one mint in an offer, at a fixed total price in SOL. Buyers take all or part of
it; each take moves the buyer's SOL to the seller (plus a fee to the desk) and the tokens from the
offer's vault to the buyer, in one transaction: all of it happens or none of it does. The seller can
cancel at any time and gets back everything left in the vault, and the offer's rent.

This file is the model the proofs are about. The on-chain program (written later, in lean-svm) is tied
to it by separate proofs.

## What is in the state

* `tok w m`: wallet `w`'s token account for mint `m`: `none` if it does not exist, else its balance.
* `sol w`: wallet `w`'s SOL balance, in lamports.
* `offer i`: the offer at address `i`, if open. An offer's address is a fresh keypair the seller makes,
  so nobody else can create an account there first (the bug class of quicknode/solana-program-examples
  PR #234 does not arise). Its vault's token balance and the lamports its two accounts hold (the offer
  account and the vault) are stored in the offer.
* `feeBox`: the lamports in the desk's fee account above its own rent. Only the program can take
  lamports out of it, and only to the fee wallet fixed in the program.
* `now`: the clock's unix time.

## Solana's rent rule

After a transaction, a wallet holds either 0 lamports or at least `rentMin`, the rent-exempt minimum of
an empty account (329,600 lamports: 128 bytes at 2,575 lamports a byte). A transfer that would leave a wallet in between fails. This is why
fees go to a program-owned fee box and not straight to a wallet: a fee wallet that someone emptied would
otherwise make every small fee fail, and so every small take.
-/

namespace Otc

/-- A token account's balance is a `u64`. -/
def u64Limit : Nat := 2 ^ 64

/-- The rent-exempt minimum of an empty system account, in lamports. -/
def rentMin : Nat := 329600

/-- Fees are in basis points: `10000` is 100%. -/
def bpsDenom : Nat := 10000

/-- The highest fee the program may ever charge: 1% of the SOL a take pays the seller. -/
def capBps : Nat := 100

/-- The desk's fixed settings: compiled into the program, and frozen with it. -/
structure Config where
  /-- The fee, in basis points of what the seller receives. -/
  feeBps : Nat
  /-- The only wallet the fee box ever pays. -/
  feeWallet : Nat
  feeBps_le_cap : feeBps ≤ capBps

/-- Why an instruction fails. -/
inductive Failure
  | noOffer
  | offerExists
  | wrongMint
  | sellerIsBuyer
  | notTaker
  | expired
  | zeroAmount
  | tooMuch
  | priceAboveMax
  | notSeller
  | noTokenAccount
  | insufficientFunds
  | overflow
  | rent
  | sameAccount
  deriving DecidableEq, Repr

abbrev Wallet := Nat
abbrev Mint := Nat

/-- An open offer. -/
structure Offer where
  seller : Wallet
  mint : Mint
  /-- How many tokens the offer sells in all. -/
  amount : Nat
  /-- The price of all `amount` tokens, in lamports. -/
  price : Nat
  /-- How many tokens takes have bought so far. -/
  sold : Nat
  /-- The vault's token balance. -/
  vault : Nat
  /-- The lamports the offer account and the vault hold; they go back to the seller on cancel. -/
  rent : Nat
  /-- Takes must land strictly before this unix time, if set. -/
  expiry : Option Nat
  /-- If set, only this wallet may take. -/
  taker : Option Wallet
  /-- Lamports paid to the seller by takes so far. The program does not store this; the model keeps it
  so the theorems can state what the seller has been paid. -/
  paid : Nat
  deriving DecidableEq, Repr

structure State where
  tok : Wallet → Mint → Option Nat
  sol : Wallet → Nat
  offer : Nat → Option Offer
  feeBox : Nat
  now : Nat

/-! ## Prices -/

/-- What `qty` tokens of an offer cost: the proportional share of the price, rounded up, so the seller
is never paid less than the exact share. Computed by the program with a 128-bit multiply and divide. -/
def cost (o : Offer) (qty : Nat) : Nat := (qty * o.price + o.amount - 1) / o.amount

/-- The desk's fee on `c` lamports paid to a seller, rounded down. -/
def fee (cfg : Config) (c : Nat) : Nat := c * cfg.feeBps / bpsDenom

/-- A wallet balance the rent rule allows. -/
def rentOk (b : Nat) : Bool := b == 0 || decide (rentMin ≤ b)

/-- An offer with this expiry can still be taken at time `now`. -/
def live (expiry : Option Nat) (now : Nat) : Bool :=
  match expiry with
  | some e => decide (now < e)
  | none => true

/-- `buyer` may take an offer restricted to `taker`. -/
def mayTake (taker : Option Wallet) (buyer : Wallet) : Bool :=
  match taker with
  | some t => t == buyer
  | none => true

/-! ## Updates -/

def setTok (s : State) (w : Wallet) (m : Mint) (v : Option Nat) : State :=
  { s with tok := fun w' m' => if w' = w ∧ m' = m then v else s.tok w' m' }

def setSol (s : State) (w : Wallet) (v : Nat) : State :=
  { s with sol := fun w' => if w' = w then v else s.sol w' }

def setOffer (s : State) (i : Nat) (o : Option Offer) : State :=
  { s with offer := fun i' => if i' = i then o else s.offer i' }

def setFee (s : State) (f : Nat) : State := { s with feeBox := f }

def setNow (s : State) (t : Nat) : State := { s with now := t }

/-! ## The program's instructions -/

/-- `make(amount, price, expiry, taker)`, signed by `seller`, creating the offer at the fresh address `i`.
The seller's transaction creates the offer account and the vault, paying `rent` lamports for them, and
the program moves `amount` tokens from the seller's token account into the vault. The program refuses
mints that could move, hide or freeze tokens in the vault (a freeze authority, a permanent delegate,
transfer fees or hooks, and similar Token-2022 extensions), so the model's tokens move exactly as asked. -/
def make (s : State) (seller : Wallet) (i : Nat) (mint : Mint) (amount price rent : Nat)
    (expiry : Option Nat) (taker : Option Wallet) : Except Failure State :=
  match s.offer i with
  | some _ => .error .offerExists
  | none =>
  if ¬ (0 < amount ∧ 0 < price) then .error .zeroAmount else
  if ¬ (amount < u64Limit ∧ price < u64Limit) then .error .overflow else
  if ¬ rentMin ≤ rent then .error .rent else
  match s.tok seller mint with
  | none => .error .noTokenAccount
  | some b =>
  if ¬ amount ≤ b then .error .insufficientFunds else
  if ¬ rent ≤ s.sol seller then .error .insufficientFunds else
  if ¬ rentOk (s.sol seller - rent) then .error .rent else
  .ok (setOffer (setSol (setTok s seller mint (some (b - amount))) seller (s.sol seller - rent)) i
    (some { seller, mint, amount, price, sold := 0, vault := amount, rent, expiry, taker, paid := 0 }))

/-- `take(qty, maxPay)`, signed by `buyer`, on the offer at `i`, naming the mint the buyer expects.
The buyer pays `cost o qty` lamports to the seller and the fee on it to the fee box, and receives `qty`
tokens from the vault. `maxPay` bounds what the buyer pays in all, so a seller who cancels and re-makes
an offer at the same address on worse terms can only make the take fail. -/
def take (cfg : Config) (s : State) (buyer : Wallet) (i : Nat) (mint : Mint) (qty maxPay : Nat) :
    Except Failure State :=
  match s.offer i with
  | none => .error .noOffer
  | some o =>
  if mint ≠ o.mint then .error .wrongMint else
  if buyer = o.seller then .error .sellerIsBuyer else
  if ¬ mayTake o.taker buyer then .error .notTaker else
  if ¬ live o.expiry s.now then .error .expired else
  if ¬ 0 < qty then .error .zeroAmount else
  if ¬ qty ≤ o.amount - o.sold then .error .tooMuch else
  let c := cost o qty
  let f := fee cfg c
  if ¬ c + f ≤ maxPay then .error .priceAboveMax else
  match s.tok buyer o.mint with
  | none => .error .noTokenAccount
  | some bt =>
  -- the buyer's SOL: to the seller, then to the fee box
  if ¬ c + f ≤ s.sol buyer then .error .insufficientFunds else
  if ¬ rentOk (s.sol buyer - (c + f)) then .error .rent else
  if ¬ rentOk (s.sol o.seller + c) then .error .rent else
  -- the tokens, out of the vault
  if ¬ qty ≤ o.vault then .error .insufficientFunds else
  if ¬ bt + qty < u64Limit then .error .overflow else
  .ok (setFee (setOffer (setTok (setSol (setSol s buyer (s.sol buyer - (c + f))) o.seller (s.sol o.seller + c))
          buyer o.mint (some (bt + qty))) i
          (some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + c }))
        (s.feeBox + f))

/-- `cancel()`, signed by `signer`, on the offer at `i`. Allowed at any time, expired or not, sold out
or not. The whole vault goes to the seller's token account, then the vault and the offer account
close and their lamports go to the seller. -/
def cancel (s : State) (signer : Wallet) (i : Nat) : Except Failure State :=
  match s.offer i with
  | none => .error .noOffer
  | some o =>
  if signer ≠ o.seller then .error .notSeller else
  match s.tok o.seller o.mint with
  | none => .error .noTokenAccount
  | some b =>
  if ¬ b + o.vault < u64Limit then .error .overflow else
  if ¬ rentOk (s.sol o.seller + o.rent) then .error .rent else
  .ok (setOffer (setSol (setTok s o.seller o.mint (some (b + o.vault))) o.seller (s.sol o.seller + o.rent))
    i none)

/-- `sweep(a)`, by anyone: `a` lamports of the fee box go to the fixed fee wallet. The caller picks `a`. The
program itself only refuses to empty the fee box; it is Solana's rent rule that refuses a sweep leaving the fee
box below its rent, which here is `a ≤ feeBox` (`feeBox` counts only the lamports above the rent). So the
program never needs to know what rent is, and a change in rent can never block a sweep. -/
def sweep (cfg : Config) (s : State) (a : Nat) : Except Failure State :=
  if ¬ a ≤ s.feeBox then .error .rent else
  if ¬ rentOk (s.sol cfg.feeWallet + a) then .error .rent else
  .ok (setFee (setSol s cfg.feeWallet (s.sol cfg.feeWallet + a)) (s.feeBox - a))

/-! ## What anyone can do without the program -/

/-- A wallet sends SOL to another wallet. -/
def solTransfer (s : State) (src dst : Wallet) (a : Nat) : Except Failure State :=
  if src = dst then .error .sameAccount else
  if ¬ a ≤ s.sol src then .error .insufficientFunds else
  if ¬ (rentOk (s.sol src - a) ∧ rentOk (s.sol dst + a)) then .error .rent else
  .ok (setSol (setSol s src (s.sol src - a)) dst (s.sol dst + a))

/-- A wallet sends tokens to another wallet's token account. -/
def tokTransfer (s : State) (src dst : Wallet) (m : Mint) (a : Nat) : Except Failure State :=
  if src = dst then .error .sameAccount else
  match s.tok src m, s.tok dst m with
  | none, _ => .error .noTokenAccount
  | _, none => .error .noTokenAccount
  | some bs, some bd =>
  if ¬ a ≤ bs then .error .insufficientFunds else
  if ¬ bd + a < u64Limit then .error .overflow else
  .ok (setTok (setTok s src m (some (bs - a))) dst m (some (bd + a)))

/-- A wallet sends tokens straight into an offer's vault: a vault is an ordinary token account. -/
def donateTok (s : State) (src : Wallet) (i : Nat) (a : Nat) : Except Failure State :=
  match s.offer i with
  | none => .error .noOffer
  | some o =>
  match s.tok src o.mint with
  | none => .error .noTokenAccount
  | some bs =>
  if ¬ a ≤ bs then .error .insufficientFunds else
  if ¬ o.vault + a < u64Limit then .error .overflow else
  .ok (setOffer (setTok s src o.mint (some (bs - a))) i (some { o with vault := o.vault + a }))

/-- A wallet sends SOL straight to an offer's accounts. -/
def donateRent (s : State) (src : Wallet) (i : Nat) (a : Nat) : Except Failure State :=
  match s.offer i with
  | none => .error .noOffer
  | some o =>
  if ¬ a ≤ s.sol src then .error .insufficientFunds else
  if ¬ rentOk (s.sol src - a) then .error .rent else
  .ok (setOffer (setSol s src (s.sol src - a)) i (some { o with rent := o.rent + a }))

/-- A wallet sends SOL straight to the fee box. -/
def donateFee (s : State) (src : Wallet) (a : Nat) : Except Failure State :=
  if ¬ a ≤ s.sol src then .error .insufficientFunds else
  if ¬ rentOk (s.sol src - a) then .error .rent else
  .ok (setFee (setSol s src (s.sol src - a)) (s.feeBox + a))

/-- Anyone can create a wallet's token account for a mint (its rent is outside the model). -/
def createTok (s : State) (w : Wallet) (m : Mint) : Except Failure State :=
  match s.tok w m with
  | none => .ok (setTok s w m (some 0))
  | some _ => .error .offerExists

/-- A wallet closes its own empty token account. -/
def closeTok (s : State) (w : Wallet) (m : Mint) : Except Failure State :=
  match s.tok w m with
  | some 0 => .ok (setTok s w m none)
  | _ => .error .noTokenAccount

/-- Time passes. -/
def tick (s : State) (t : Nat) : Except Failure State :=
  if s.now ≤ t then .ok (setNow s t) else .error .expired

/-! ## Runs

`W` bounds the wallets and `I` the offer addresses a run uses, so totals are finite sums. Every theorem
holds for every `W` and `I`. -/

inductive Step (cfg : Config) (W I : Nat) : State → State → Prop
  | make {s s'} (seller i mint amount price rent expiry taker) (hw : seller < W) (hi : i < I)
      (h : make s seller i mint amount price rent expiry taker = .ok s') : Step cfg W I s s'
  | take {s s'} (buyer i mint qty maxPay) (hw : buyer < W)
      (h : take cfg s buyer i mint qty maxPay = .ok s') : Step cfg W I s s'
  | cancel {s s'} (signer i) (h : cancel s signer i = .ok s') : Step cfg W I s s'
  | sweep {s s'} (a) (hf : cfg.feeWallet < W) (h : sweep cfg s a = .ok s') : Step cfg W I s s'
  | solTransfer {s s'} (src dst a) (hs : src < W) (hd : dst < W)
      (h : solTransfer s src dst a = .ok s') : Step cfg W I s s'
  | tokTransfer {s s'} (src dst m a) (hs : src < W) (hd : dst < W)
      (h : tokTransfer s src dst m a = .ok s') : Step cfg W I s s'
  | donateTok {s s'} (src i a) (hs : src < W) (h : donateTok s src i a = .ok s') : Step cfg W I s s'
  | donateRent {s s'} (src i a) (hs : src < W) (h : donateRent s src i a = .ok s') : Step cfg W I s s'
  | donateFee {s s'} (src a) (hs : src < W) (h : donateFee s src a = .ok s') : Step cfg W I s s'
  | createTok {s s'} (w m) (hw : w < W) (h : createTok s w m = .ok s') : Step cfg W I s s'
  | closeTok {s s'} (w m) (h : closeTok s w m = .ok s') : Step cfg W I s s'
  | tick {s s'} (t) (h : tick s t = .ok s') : Step cfg W I s s'

inductive Reachable (cfg : Config) (W I : Nat) (s₀ : State) : State → Prop
  | init : Reachable cfg W I s₀ s₀
  | step {s s'} : Reachable cfg W I s₀ s → Step cfg W I s s' → Reachable cfg W I s₀ s'

/-! ## Totals -/

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def vaultOf (o : Option Offer) (m : Mint) : Nat :=
  match o with
  | some o => if o.mint = m then o.vault else 0
  | none => 0

def rentOf (o : Option Offer) : Nat :=
  match o with
  | some o => o.rent
  | none => 0

/-- Every token of mint `m`: in the first `W` wallets' token accounts and the first `I` offers' vaults. -/
def tokTotal (W I : Nat) (s : State) (m : Mint) : Nat :=
  sumTo W (fun w => (s.tok w m).getD 0) + sumTo I (fun i => vaultOf (s.offer i) m)

/-- Every lamport: in the first `W` wallets, the first `I` offers' accounts and the fee box. -/
def solTotal (W I : Nat) (s : State) : Nat :=
  sumTo W s.sol + sumTo I (fun i => rentOf (s.offer i)) + s.feeBox

end Otc
