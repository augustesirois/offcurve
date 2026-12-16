import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
} from '@solana/web3.js'
import {
  TOKEN_PROGRAM_ID, TOKEN_2022_PROGRAM_ID, MINT_SIZE, getAssociatedTokenAddressSync,
  createAssociatedTokenAccountIdempotentInstruction, createInitializeMint2Instruction, createMintToInstruction,
  getTokenMetadata,
} from '@solana/spl-token'
import { CLUSTER, PROGRAM_ID, RPC_URL } from '../shared/config'

// ───────── the deployed program (mainnet; devnet's are in git history) ─────────
export const PROGRAM = new PublicKey(PROGRAM_ID)
export const FEE_BOX = new PublicKey('4nM4u1b9sRz7RYNEcgcYhGpGZ1P8N8TjQtPZXusYKARd')
export const FEE_WALLET = new PublicKey('7NJEQpGyq6W7bSN1G21tCncvqwjEhQjvpVa6WseuQhn8')
export const DEVNET = CLUSTER === 'devnet'
export const FEE_BPS = 50n
export const OFFER_LEN = 168
const METAPLEX = new PublicKey('metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s')

export const conn = new Connection(RPC_URL, { commitment: 'confirmed' })

// The program's custom errors, in words.
export const ERRORS: Record<number, string> = {
  1: 'This offer is closed.',
  2: 'This offer changed or closed. Refresh and try again.',
  3: "The desk doesn't take this token (freeze authority, or transfer fees or hooks).",
  4: 'Amount, price and quantity must be above zero.',
  5: 'This offer is private, for another wallet.',
  6: 'This offer has expired.',
  7: 'Not that many tokens left.',
  8: 'The price moved past your maximum.',
  9: "The desk couldn't use a vault for this token. Nothing moved.",
  10: "That isn't the desk's fee box.",
}

// ───────── prices, exactly as the program computes them ─────────
/** What `qty` tokens cost: ⌈qty × price / amount⌉ lamports. Rounded up, for the seller. */
export const cost = (qty: bigint, price: bigint, amount: bigint) => (qty * price + amount - 1n) / amount
/** The desk's fee on a cost: ⌊c × 50 / 10000⌋, paid by the buyer on top. */
export const fee = (c: bigint) => (c * FEE_BPS) / 10000n

// ───────── offers ─────────
export interface Offer {
  key: PublicKey
  open: boolean
  bump: number
  decimals: number
  tokProg: PublicKey
  seller: PublicKey
  mint: PublicKey
  vault: PublicKey
  taker: PublicKey | null
  amount: bigint
  price: bigint
  sold: bigint
  expiry: number | null
  rent: number
}

export function decodeOffer(key: PublicKey, data: Uint8Array, lamports: number): Offer {
  const v = new DataView(data.buffer, data.byteOffset, data.byteLength)
  const pk = (o: number) => new PublicKey(data.slice(o, o + 32))
  const expires = data[4] === 1
  const priv = data[5] === 1
  return {
    key,
    open: data[0] === 1,
    bump: data[1],
    decimals: data[2],
    tokProg: data[3] === 1 ? TOKEN_2022_PROGRAM_ID : TOKEN_PROGRAM_ID,
    seller: pk(8),
    mint: pk(40),
    vault: pk(72),
    taker: priv ? pk(104) : null,
    amount: v.getBigUint64(136, true),
    price: v.getBigUint64(144, true),
    sold: v.getBigUint64(152, true),
    expiry: expires ? Number(v.getBigUint64(160, true)) : null,
    rent: lamports,
  }
}

export async function fetchOffers(): Promise<Offer[]> {
  const list = await conn.getProgramAccounts(PROGRAM, { filters: [{ dataSize: OFFER_LEN }] })
  return list
    .map(({ pubkey, account }) => decodeOffer(pubkey, account.data, account.lamports))
    .filter((o) => o.open)
}

export async function fetchOffer(key: PublicKey): Promise<Offer | null> {
  const a = await conn.getAccountInfo(key)
  if (!a || !a.owner.equals(PROGRAM) || a.data.length !== OFFER_LEN) return null
  const o = decodeOffer(key, a.data, a.lamports)
  return o.open ? o : null
}

export const authOf = (offer: PublicKey) =>
  PublicKey.findProgramAddressSync([new TextEncoder().encode('offr'), offer.toBytes()], PROGRAM)

// ───────── tokens ─────────
export interface TokenInfo {
  mint: PublicKey
  program: PublicKey
  decimals: number
  symbol: string // the coin's own ticker, or the first 4 letters of its mint when it has none
  named: boolean // true when the symbol is the coin's own
  name: string
  freezable: boolean
  ok: boolean // the desk would take it (best guess before the program decides)
}

const infoCache = new Map<string, Promise<TokenInfo | null>>()

export function tokenInfo(mint: PublicKey): Promise<TokenInfo | null> {
  const k = mint.toBase58()
  let p = infoCache.get(k)
  if (!p) {
    p = loadTokenInfo(mint)
    infoCache.set(k, p)
    // a miss may only mean the RPC hasn't seen a brand-new mint yet (or was busy): ask again next time
    p.then((i) => { if (!i) infoCache.delete(k) }, () => infoCache.delete(k))
  }
  return p
}

async function loadTokenInfo(mint: PublicKey): Promise<TokenInfo | null> {
  const [pda] = PublicKey.findProgramAddressSync(
    [new TextEncoder().encode('metadata'), METAPLEX.toBytes(), mint.toBytes()], METAPLEX)
  const [a, md] = await conn.getMultipleAccountsInfo([mint, pda])
  if (!a || a.data.length < 82) return null
  const program = a.owner
  if (!program.equals(TOKEN_PROGRAM_ID) && !program.equals(TOKEN_2022_PROGRAM_ID)) return null
  const d = a.data
  const decimals = d[44]
  const freezable = new DataView(d.buffer, d.byteOffset).getUint32(46, true) !== 0
  let symbol = ''
  let name = ''
  try {
    if (md) ({ name, symbol } = readMetaplex(md.data))
    if (!symbol && program.equals(TOKEN_2022_PROGRAM_ID) && d.length > 165) {
      const m = await getTokenMetadata(conn, mint, 'confirmed', TOKEN_2022_PROGRAM_ID)
      if (m) { symbol = m.symbol; name = m.name }
    }
  } catch { /* no metadata is fine */ }
  const short = mint.toBase58().slice(0, 4)
  return {
    mint, program, decimals, freezable,
    symbol: clean(symbol) || short,
    named: !!clean(symbol),
    name: clean(name) || `Token ${short}…`,
    ok: !freezable,
  }
}

const clean = (s: string) => s.replace(/\0/g, '').trim().slice(0, 24)

function readMetaplex(data: Uint8Array): { name: string; symbol: string } {
  const v = new DataView(data.buffer, data.byteOffset, data.byteLength)
  let o = 1 + 32 + 32
  const str = () => {
    const n = v.getUint32(o, true)
    o += 4
    const s = new TextDecoder().decode(data.slice(o, o + n))
    o += n
    return s
  }
  const name = str()
  const symbol = str()
  return { name, symbol }
}

export interface Holding { mint: PublicKey; program: PublicKey; amount: bigint; decimals: number }

/** The wallet's non-empty token balances, in both token programs. */
export async function holdings(owner: PublicKey): Promise<Holding[]> {
  const out: Holding[] = []
  for (const program of [TOKEN_PROGRAM_ID, TOKEN_2022_PROGRAM_ID]) {
    const r = await conn.getParsedTokenAccountsByOwner(owner, { programId: program })
    for (const { account } of r.value) {
      const info = account.data.parsed?.info
      if (!info) continue
      const amount = BigInt(info.tokenAmount.amount)
      if (amount === 0n || info.state === 'frozen') continue
      out.push({ mint: new PublicKey(info.mint), program, amount, decimals: info.tokenAmount.decimals })
    }
  }
  return out.sort((a, b) => (b.amount > a.amount ? 1 : -1))
}

// ───────── the four instructions ─────────
const u64 = (v: bigint) => {
  const b = new Uint8Array(8)
  new DataView(b.buffer).setBigUint64(0, v, true)
  return b
}
const cat = (...parts: Uint8Array[]) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0))
  let o = 0
  for (const p of parts) { out.set(p, o); o += p.length }
  return out
}
const ix = (data: Uint8Array, keys: [PublicKey, boolean, boolean][]) =>
  new TransactionInstruction({
    programId: PROGRAM,
    data: data as Buffer,
    keys: keys.map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })),
  })

export interface MakeArgs {
  seller: PublicKey
  token: TokenInfo
  amount: bigint
  price: bigint
  expiry: number | null
  taker: PublicKey | null
}

export async function makeTx(a: MakeArgs): Promise<{ tx: Transaction; offer: Keypair }> {
  const offer = Keypair.generate()
  const [auth, bump] = authOf(offer.publicKey)
  const vault = getAssociatedTokenAddressSync(a.token.mint, auth, true, a.token.program)
  const sellerTok = getAssociatedTokenAddressSync(a.token.mint, a.seller, false, a.token.program)
  const rent = await conn.getMinimumBalanceForRentExemption(OFFER_LEN)
  const flags = (a.expiry !== null ? 1 : 0) | (a.taker !== null ? 2 : 0)
  const data = cat(
    new Uint8Array([0, bump, flags, 0, 0, 0, 0, 0]),
    u64(a.amount), u64(a.price), u64(BigInt(a.expiry ?? 0)),
    (a.taker ?? PublicKey.default).toBytes(),
  )
  const tx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: a.seller, newAccountPubkey: offer.publicKey, lamports: rent, space: OFFER_LEN, programId: PROGRAM,
    }),
    createAssociatedTokenAccountIdempotentInstruction(a.seller, vault, auth, a.token.mint, a.token.program),
    ix(data, [
      [a.seller, true, true],
      [offer.publicKey, true, true],
      [auth, false, false],
      [a.token.mint, false, false],
      [sellerTok, false, true],
      [vault, false, true],
      [a.token.program, false, false],
    ]),
  )
  return { tx, offer }
}

export function takeTx(buyer: PublicKey, o: Offer, qty: bigint): { tx: Transaction; pay: bigint; fee: bigint } {
  const [auth] = authOf(o.key)
  const buyerTok = getAssociatedTokenAddressSync(o.mint, buyer, false, o.tokProg)
  const c = cost(qty, o.price, o.amount)
  const f = fee(c)
  const tx = new Transaction().add(
    createAssociatedTokenAccountIdempotentInstruction(buyer, buyerTok, buyer, o.mint, o.tokProg),
    ix(cat(new Uint8Array([1, 0, 0, 0, 0, 0, 0, 0]), u64(qty), u64(c + f)), [
      [buyer, true, true],
      [o.key, false, true],
      [o.seller, false, true],
      [auth, false, false],
      [o.mint, false, false],
      [o.vault, false, true],
      [buyerTok, false, true],
      [FEE_BOX, false, true],
      [o.tokProg, false, false],
      [SystemProgram.programId, false, false],
    ]),
  )
  return { tx, pay: c, fee: f }
}

export function cancelTx(seller: PublicKey, o: Offer): Transaction {
  const [auth] = authOf(o.key)
  const sellerTok = getAssociatedTokenAddressSync(o.mint, seller, false, o.tokProg)
  return new Transaction().add(
    createAssociatedTokenAccountIdempotentInstruction(seller, sellerTok, seller, o.mint, o.tokProg),
    ix(new Uint8Array([2]), [
      [seller, true, true],
      [o.key, false, true],
      [auth, false, false],
      [o.mint, false, false],
      [o.vault, false, true],
      [sellerTok, false, true],
      [o.tokProg, false, false],
    ]),
  )
}

/** Fee box lamports a sweep can move now: everything above the rent of an empty account. */
export async function sweepable(): Promise<{ box: number; rent: number; out: number }> {
  const [box, rent] = await Promise.all([conn.getBalance(FEE_BOX), conn.getMinimumBalanceForRentExemption(0)])
  return { box, rent, out: Math.max(0, box - rent) }
}

export function sweepTx(amount: bigint): Transaction {
  const d = new Uint8Array(16)
  d[0] = 3
  d.set(u64(amount), 8)
  return new Transaction().add(ix(d, [[FEE_BOX, false, true], [FEE_WALLET, false, true]]))
}

/** Devnet only: a fresh test token (6 decimals, no freeze authority), 1,000,000 of it to the owner. */
export async function testTokenTx(owner: PublicKey): Promise<{ tx: Transaction; mint: Keypair }> {
  const mint = Keypair.generate()
  const rent = await conn.getMinimumBalanceForRentExemption(MINT_SIZE)
  const ata = getAssociatedTokenAddressSync(mint.publicKey, owner, false, TOKEN_PROGRAM_ID)
  const tx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: owner, newAccountPubkey: mint.publicKey, lamports: rent, space: MINT_SIZE, programId: TOKEN_PROGRAM_ID,
    }),
    createInitializeMint2Instruction(mint.publicKey, 6, owner, null, TOKEN_PROGRAM_ID),
    createAssociatedTokenAccountIdempotentInstruction(owner, ata, owner, mint.publicKey, TOKEN_PROGRAM_ID),
    createMintToInstruction(mint.publicKey, ata, owner, 1_000_000n * 1_000_000n, [], TOKEN_PROGRAM_ID),
  )
  return { tx, mint }
}

const TOKEN_ERRORS: Record<number, string> = {
  1: 'Not enough tokens in that account.',
  3: "The token account doesn't match the mint.",
  4: "That token account isn't yours.",
  17: 'That token account is frozen.',
}

/** A readable reason from a failed send or simulation. The first program that failed, in the logs, says whose
 * error code it is: ours, a token program's, or the runtime's. */
export function explain(e: unknown): string {
  const text = String((e as { message?: string })?.message ?? e)
  const logs = (e as { logs?: string[] })?.logs ?? []
  const all = text + '\n' + logs.join('\n')
  if (/User rejected|rejected the request|denied|cancell?ed/i.test(all)) return 'You said no in your wallet, so nothing was sent and nothing changed.'
  if (/AccountNotFound|InvalidAccountForFee/.test(all)) return DEVNET ? 'Your wallet has no devnet SOL yet. Get some free at faucet.solana.com.' : 'Your wallet has no SOL yet. It needs a little for the network fee.'
  if (/insufficient lamports|InsufficientFundsForFee|insufficient funds for fee/i.test(all)) return 'Not enough SOL for this.'
  if (/InsufficientFundsForRent/i.test(all)) return 'An account would end up below its rent.'
  const failed = logs.find((l) => / failed: /.test(l))
  const m = failed?.match(/^Program (\w+) failed: custom program error: 0x([0-9a-f]+)/i)
  if (m) {
    const n = parseInt(m[2], 16)
    if (m[1] === PROGRAM.toBase58() && ERRORS[n]) return ERRORS[n]
    if ((m[1] === TOKEN_PROGRAM_ID.toBase58() || m[1] === TOKEN_2022_PROGRAM_ID.toBase58()) && TOKEN_ERRORS[n]) return TOKEN_ERRORS[n]
  }
  if (!logs.length) {
    // no logs (a status error): only an error from our own program's instruction can be read safely
    const c = all.match(/"Custom":(\d+)/)
    if (c && ERRORS[Number(c[1])] && /InstructionError/.test(all)) return ERRORS[Number(c[1])]
  }
  if (/blockhash/i.test(all)) return 'It took too long. Try again.'
  if (/IllegalOwner|InvalidAccountOwner|UninitializedAccount/.test(all)) return 'This offer just closed: it sold out or the seller took it back. Nothing moved.'
  // never show raw chain output like {"InstructionError":[1,"IllegalOwner"]}
  if (/InstructionError|^\s*[{[]/.test(text)) return "Something on chain didn't match, so nothing moved. Refresh the page and try again."
  return text.split('\n')[0].slice(0, 160)
}
