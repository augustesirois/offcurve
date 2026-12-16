// offcurve on chain: reading offers and building unsigned transactions.
// Mirrors web/src/app/chain.ts, the desk's own client. No private key of the user ever passes through here.
import { createHash } from 'node:crypto'
import {
  Connection, Keypair, PublicKey, SystemProgram, TransactionInstruction, TransactionMessage, VersionedTransaction,
} from '@solana/web3.js'
import {
  TOKEN_PROGRAM_ID, TOKEN_2022_PROGRAM_ID, getAssociatedTokenAddressSync,
  createAssociatedTokenAccountIdempotentInstruction, getTokenMetadata,
} from '@solana/spl-token'

export const NETWORKS = {
  mainnet: {
    program: 'AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9',
    feeBox: '4nM4u1b9sRz7RYNEcgcYhGpGZ1P8N8TjQtPZXusYKARd',
    feeWallet: '7NJEQpGyq6W7bSN1G21tCncvqwjEhQjvpVa6WseuQhn8',
    codeSha256: '173803690a20600a89a05366afef1d7c5c8930d1a8e4194028eeda58bb30d0e0',
    frozen: true, // upgrade authority removed on 2026-12-16
    rpc: 'https://api.mainnet-beta.solana.com',
  },
  devnet: {
    program: 'FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd',
    feeBox: 'RZ3yF32zuaYMJiCYyTFxzxwG7EztTKc8RyrHBgFuKbt',
    feeWallet: '6hy4x7KSJEAEhwTU4dMCfhdGLHnxac4fE56puqevuEXZ',
    codeSha256: 'bfedb892388f4e34fb1602de678e96b75046561ac179353a553a14d08785b750',
    frozen: false,
    rpc: 'https://api.devnet.solana.com',
  },
}
export const CODE_LEN = 13656
export const FEE_BPS = 50n
export const OFFER_LEN = 168
const METAPLEX = new PublicKey('metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s')
const BPF_UPGRADEABLE = new PublicKey('BPFLoaderUpgradeab1e11111111111111111111111')

const NAME = (process.env.OFFCURVE_NETWORK ?? 'mainnet').toLowerCase()
if (!NETWORKS[NAME]) throw new Error(`OFFCURVE_NETWORK must be mainnet or devnet, not ${NAME}`)
export const NET = { name: NAME, ...NETWORKS[NAME] }
export const PROGRAM = new PublicKey(NET.program)
export const FEE_BOX = new PublicKey(NET.feeBox)
// OFFCURVE_RPC_URL if set; on the hosted server, the site's Helius URL pointed at this network; else the public RPC.
const helius = process.env.HELIUS_RPC_URL?.replace(/\/\/(devnet|mainnet)\.helius-rpc\.com/, `//${NAME}.helius-rpc.com`)
export const conn = new Connection(process.env.OFFCURVE_RPC_URL || helius || NET.rpc, { commitment: 'confirmed' })

export const ERRORS = {
  1: 'This offer is closed.',
  2: "An account doesn't match the offer.",
  3: "The desk doesn't take this token (freeze authority, or transfer fees or hooks).",
  4: 'Amount, price and quantity must be above zero.',
  5: 'This offer is private, for another wallet.',
  6: 'This offer has expired.',
  7: 'Not that many tokens left.',
  8: 'The price moved past your maximum.',
  9: "The vault isn't right.",
  10: "That isn't the desk's fee box.",
}

// ───────── numbers ─────────
/** What `qty` tokens cost: ⌈qty × price / amount⌉ lamports, exactly as the program computes it. */
export const cost = (qty, price, amount) => (qty * price + amount - 1n) / amount
/** The fee on a cost: ⌊c × 50 / 10000⌋, paid by the buyer on top. */
export const fee = (c) => (c * FEE_BPS) / 10000n

/** A decimal string as a fraction [num, den]. Refuses anything that isn't a plain non-negative decimal. */
export function parseDecimal(s, what) {
  const t = String(s).trim()
  if (!/^\d+(\.\d+)?$/.test(t)) throw new Error(`${what} must be a plain decimal number like 1000000 or 0.0005, not "${s}"`)
  const [i, f = ''] = t.split('.')
  return [BigInt(i + f), 10n ** BigInt(f.length)]
}
/** Whole tokens (decimal string) → raw units. Refuses more precision than the mint has. */
export function toRaw(s, decimals, what) {
  const [n, d] = parseDecimal(s, what)
  const scale = 10n ** BigInt(decimals)
  if ((n * scale) % d !== 0n) throw new Error(`${what} has more decimal places than the token's ${decimals}`)
  return (n * scale) / d
}
export function fmtUnits(raw, decimals) {
  const s = raw.toString().padStart(decimals + 1, '0')
  const i = s.slice(0, s.length - decimals)
  const f = s.slice(s.length - decimals).replace(/0+$/, '')
  return f ? `${i}.${f}` : i
}
export const fmtSol = (lamports) => fmtUnits(lamports, 9)
/** SOL per whole token, as a decimal string with up to 12 significant digits after the point. */
export function perToken(price, amount, decimals) {
  const num = price * 10n ** BigInt(decimals) // lamports × 10^dec
  const den = amount * 1_000_000_000n
  const scale = 10n ** 18n
  return fmtUnits((num * scale) / den, 18)
}
/** Compare the per-token price of (price, amount) with a decimal limit in SOL per whole token. */
export function perTokenCmp(price, amount, decimals, limit) {
  const [n, d] = parseDecimal(limit, 'price limit')
  const left = price * 10n ** BigInt(decimals) * d
  const right = n * amount * 1_000_000_000n
  return left < right ? -1 : left > right ? 1 : 0
}

// ───────── offers ─────────
const pk = (data, o) => new PublicKey(data.slice(o, o + 32))
export function decodeOffer(key, data, lamports) {
  const v = new DataView(data.buffer, data.byteOffset, data.byteLength)
  return {
    key,
    open: data[0] === 1,
    bump: data[1],
    decimals: data[2],
    tokProg: data[3] === 1 ? TOKEN_2022_PROGRAM_ID : TOKEN_PROGRAM_ID,
    seller: pk(data, 8),
    mint: pk(data, 40),
    vault: pk(data, 72),
    taker: data[5] === 1 ? pk(data, 104) : null,
    amount: v.getBigUint64(136, true),
    price: v.getBigUint64(144, true),
    sold: v.getBigUint64(152, true),
    expiry: data[4] === 1 ? Number(v.getBigUint64(160, true)) : null,
    rent: lamports,
  }
}

export async function fetchOffers(filters = []) {
  const list = await conn.getProgramAccounts(PROGRAM, { filters: [{ dataSize: OFFER_LEN }, ...filters] })
  return list.map(({ pubkey, account }) => decodeOffer(pubkey, account.data, account.lamports)).filter((o) => o.open)
}
export const sellerFilter = (seller) => ({ memcmp: { offset: 8, bytes: seller.toBase58() } })
export const mintFilter = (mint) => ({ memcmp: { offset: 40, bytes: mint.toBase58() } })

export async function fetchOffer(key) {
  const a = await conn.getAccountInfo(key)
  if (!a || !a.owner.equals(PROGRAM) || a.data.length !== OFFER_LEN) return null
  const o = decodeOffer(key, a.data, a.lamports)
  return o.open ? o : null
}

export const authOf = (offer) =>
  PublicKey.findProgramAddressSync([new TextEncoder().encode('offr'), offer.toBytes()], PROGRAM)

// ───────── tokens ─────────
const clean = (s) => String(s ?? '').replace(/[\u0000-\u001f\u007f-\u009f​-‏‪-‮⁦-⁩]/g, '').trim().slice(0, 32)

function readMetaplex(data) {
  const v = new DataView(data.buffer, data.byteOffset, data.byteLength)
  let o = 1 + 32 + 32
  const str = () => {
    const n = v.getUint32(o, true)
    o += 4
    const s = new TextDecoder().decode(data.slice(o, o + Math.min(n, 200)))
    o += n
    return s
  }
  const name = str()
  return { name, symbol: str() }
}

const infoCache = new Map()
export async function tokenInfo(mint) {
  const k = mint.toBase58()
  if (infoCache.has(k)) return infoCache.get(k)
  const [pda] = PublicKey.findProgramAddressSync(
    [new TextEncoder().encode('metadata'), METAPLEX.toBytes(), mint.toBytes()], METAPLEX)
  const [a, md] = await conn.getMultipleAccountsInfo([mint, pda])
  if (!a || a.data.length < 82) return null
  const program = a.owner
  if (!program.equals(TOKEN_PROGRAM_ID) && !program.equals(TOKEN_2022_PROGRAM_ID)) return null
  const d = a.data
  const dv = new DataView(d.buffer, d.byteOffset)
  const freezable = dv.getUint32(46, true) !== 0
  let name = ''
  let symbol = ''
  try {
    if (md) ({ name, symbol } = readMetaplex(md.data))
    if (!symbol && program.equals(TOKEN_2022_PROGRAM_ID) && d.length > 165) {
      const m = await getTokenMetadata(conn, mint, 'confirmed', TOKEN_2022_PROGRAM_ID)
      if (m) ({ name, symbol } = m)
    }
  } catch { /* no metadata is fine */ }
  const info = {
    mint, program, decimals: d[44], freezable,
    token2022: program.equals(TOKEN_2022_PROGRAM_ID),
    supply: dv.getBigUint64(36, true),
    name: clean(name), symbol: clean(symbol),
  }
  infoCache.set(k, info)
  return info
}

// ───────── the program itself ─────────
/** Reads the program's deployed bytes and upgrade authority from chain. */
export async function programStatus() {
  const a = await conn.getAccountInfo(PROGRAM)
  if (!a) return { found: false }
  if (!a.owner.equals(BPF_UPGRADEABLE)) return { found: true, loader: a.owner.toBase58() }
  const pd = new PublicKey(a.data.slice(4, 36))
  const p = await conn.getAccountInfo(pd)
  if (!p) return { found: true, programData: pd.toBase58(), readable: false }
  const deploySlot = Number(new DataView(p.data.buffer, p.data.byteOffset).getBigUint64(4, true))
  const authority = p.data[12] === 1 ? pk(p.data, 13).toBase58() : null
  const code = p.data.subarray(45)
  const sha = createHash('sha256').update(code.subarray(0, CODE_LEN)).digest('hex')
  const restZero = code.subarray(CODE_LEN).every((b) => b === 0)
  return {
    found: true,
    programData: pd.toBase58(),
    deploySlot,
    upgradeAuthority: authority,
    upgradeable: authority !== null,
    codeSha256: sha,
    codeMatchesRepo: sha === NET.codeSha256 && restZero,
  }
}

// ───────── building transactions ─────────
const u64 = (v) => {
  const b = new Uint8Array(8)
  new DataView(b.buffer).setBigUint64(0, v, true)
  return b
}
const cat = (...parts) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0))
  let o = 0
  for (const p of parts) { out.set(p, o); o += p.length }
  return out
}
const ix = (data, keys) => new TransactionInstruction({
  programId: PROGRAM,
  data: Buffer.from(data),
  keys: keys.map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })),
})

/** Compiles the instructions for `payer`, adds any one-off signers (never the user's), simulates, and
 * returns the transaction as base64 for the user's own wallet to sign. */
export async function unsigned(payer, instructions, extraSigners = []) {
  const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash('confirmed')
  const msg = new TransactionMessage({ payerKey: payer, recentBlockhash: blockhash, instructions }).compileToV0Message()
  const tx = new VersionedTransaction(msg)
  if (extraSigners.length) tx.sign(extraSigners)
  const sim = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: false })
  const err = sim.value.err
  return {
    transaction: Buffer.from(tx.serialize()).toString('base64'),
    encoding: 'base64, versioned (v0) transaction',
    needs_signature_from: payer.toBase58(),
    last_valid_block_height: lastValidBlockHeight,
    simulation: err
      ? { ok: false, error: explain({ message: JSON.stringify(err), logs: sim.value.logs ?? [] }), logs: (sim.value.logs ?? []).slice(-12) }
      : { ok: true, compute_units: sim.value.unitsConsumed ?? null },
  }
}

export async function makeIxs({ seller, token, amount, price, expiry, taker }) {
  const offer = Keypair.generate()
  const [auth, bump] = authOf(offer.publicKey)
  const vault = getAssociatedTokenAddressSync(token.mint, auth, true, token.program)
  const sellerTok = getAssociatedTokenAddressSync(token.mint, seller, false, token.program)
  const rent = await conn.getMinimumBalanceForRentExemption(OFFER_LEN)
  const flags = (expiry !== null ? 1 : 0) | (taker !== null ? 2 : 0)
  const data = cat(
    new Uint8Array([0, bump, flags, 0, 0, 0, 0, 0]),
    u64(amount), u64(price), u64(BigInt(expiry ?? 0)),
    (taker ?? PublicKey.default).toBytes(),
  )
  return {
    offer,
    rent,
    instructions: [
      SystemProgram.createAccount({ fromPubkey: seller, newAccountPubkey: offer.publicKey, lamports: rent, space: OFFER_LEN, programId: PROGRAM }),
      createAssociatedTokenAccountIdempotentInstruction(seller, vault, auth, token.mint, token.program),
      ix(data, [
        [seller, true, true], [offer.publicKey, true, true], [auth, false, false], [token.mint, false, false],
        [sellerTok, false, true], [vault, false, true], [token.program, false, false],
      ]),
    ],
  }
}

export function takeIxs(buyer, o, qty, maxPay) {
  const [auth] = authOf(o.key)
  const buyerTok = getAssociatedTokenAddressSync(o.mint, buyer, false, o.tokProg)
  return [
    createAssociatedTokenAccountIdempotentInstruction(buyer, buyerTok, buyer, o.mint, o.tokProg),
    ix(cat(new Uint8Array([1, 0, 0, 0, 0, 0, 0, 0]), u64(qty), u64(maxPay)), [
      [buyer, true, true], [o.key, false, true], [o.seller, false, true], [auth, false, false],
      [o.mint, false, false], [o.vault, false, true], [buyerTok, false, true], [FEE_BOX, false, true],
      [o.tokProg, false, false], [SystemProgram.programId, false, false],
    ]),
  ]
}

export function cancelIxs(seller, o) {
  const [auth] = authOf(o.key)
  const sellerTok = getAssociatedTokenAddressSync(o.mint, seller, false, o.tokProg)
  return [
    createAssociatedTokenAccountIdempotentInstruction(seller, sellerTok, seller, o.mint, o.tokProg),
    ix(new Uint8Array([2]), [
      [seller, true, true], [o.key, false, true], [auth, false, false], [o.mint, false, false],
      [o.vault, false, true], [sellerTok, false, true], [o.tokProg, false, false],
    ]),
  ]
}

const TOKEN_ERRORS = {
  1: 'Not enough tokens in that account.',
  3: "The token account doesn't match the mint.",
  4: "That token account isn't yours.",
  17: 'That token account is frozen.',
}

export function explain(e) {
  const text = String(e?.message ?? e)
  const logs = e?.logs ?? []
  const all = text + '\n' + logs.join('\n')
  if (/AccountNotFound|InvalidAccountForFee/.test(all)) return 'The paying wallet has no SOL on this network.'
  if (/insufficient lamports|InsufficientFundsForFee|insufficient funds/i.test(all)) return 'Not enough SOL for this.'
  if (/InsufficientFundsForRent/i.test(all)) return 'An account would end up below its rent.'
  const failed = logs.find((l) => / failed: /.test(l))
  const m = failed?.match(/^Program (\w+) failed: custom program error: 0x([0-9a-f]+)/i)
  if (m) {
    const n = parseInt(m[2], 16)
    if (m[1] === PROGRAM.toBase58() && ERRORS[n]) return ERRORS[n]
    if ((m[1] === TOKEN_PROGRAM_ID.toBase58() || m[1] === TOKEN_2022_PROGRAM_ID.toBase58()) && TOKEN_ERRORS[n]) return TOKEN_ERRORS[n]
  }
  if (!logs.length) {
    const c = all.match(/"Custom":(\d+)/)
    if (c && ERRORS[Number(c[1])] && /InstructionError/.test(all)) return ERRORS[Number(c[1])]
  }
  if (/blockhash/i.test(all)) return 'The transaction expired. Build it again.'
  return text.split('\n')[0].slice(0, 200)
}
