// Reads one offcurve offer from chain, for the link previews (api/offer.js) and their image (api/offer-image.js).
// Not a route: Vercel skips files that start with "_".

const PROGRAMS = {
  FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd: 'devnet',
  AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9: 'mainnet',
}
const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'

function b58(bytes) {
  let n = 0n
  for (const b of bytes) n = n * 256n + BigInt(b)
  let s = ''
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n }
  for (const b of bytes) { if (b !== 0) break; s = '1' + s }
  return s
}
const u64 = (d, o) => new DataView(d.buffer, d.byteOffset).getBigUint64(o, true)
export const short = (k) => `${k.slice(0, 4)}…${k.slice(-4)}`

/** Base units → a readable number, rounded, at most `maxFrac` decimals (more for tiny amounts). */
export function fmt(v, dec, maxFrac = 4) {
  const base = 10n ** BigInt(dec)
  const fs0 = dec ? (v % base).toString().padStart(dec, '0') : ''
  let keep = Math.min(maxFrac, dec)
  if (v < base && v > 0n) keep = Math.min(dec, Math.max(keep, fs0.search(/[1-9]/) + 3))
  const step = 10n ** BigInt(dec - keep)
  const r = ((v + step / 2n) / step) * step
  const fs = dec ? (r % base).toString().padStart(dec, '0').slice(0, keep).replace(/0+$/, '') : ''
  return (r / base).toLocaleString('en-US') + (fs ? '.' + fs : '')
}
/** SOL per whole token, 3 significant digits, never in e-notation. */
export function each(price, amount, dec) {
  const v = (Number(price) / 1e9) / (Number(amount) / 10 ** dec)
  return new Intl.NumberFormat('en-US', { maximumSignificantDigits: 3, maximumFractionDigits: 20 }).format(v)
}

async function rpc(url, method, params) {
  const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) })
  return (await r.json()).result
}

/** The offer, or null if the address isn't an open offcurve offer. */
export async function readOffer(key) {
  const env = process.env.HELIUS_RPC_URL
  if (!env || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(key ?? '')) return null
  // the desk is on mainnet; links shared while it was on devnet still get their picture
  let url, v
  for (const net of ['mainnet', 'devnet']) {
    url = env.replace(/\/\/(devnet|mainnet)\.helius-rpc\.com/, `//${net}.helius-rpc.com`)
    v = (await rpc(url, 'getAccountInfo', [key, { encoding: 'base64' }]))?.value
    if (v) break
  }
  if (!v || !PROGRAMS[v.owner]) return null
  const d = Uint8Array.from(atob(v.data[0]), (c) => c.charCodeAt(0))
  if (d.length !== 168 || d[0] !== 1) return null
  const mint = b58(d.slice(40, 72))
  let sym = ''
  try {
    const a = await rpc(url, 'getAsset', { id: mint })
    // names are written by whoever made the coin: keep letters, digits and a few marks, and keep it short
    sym = String(a?.content?.metadata?.symbol ?? a?.token_info?.symbol ?? '').replace(/[^\p{L}\p{N}_.-]/gu, '').slice(0, 10)
  } catch { /* no symbol: the mint stands in */ }
  return {
    key,
    network: PROGRAMS[v.owner],
    dec: d[2],
    mint,
    sym,
    amount: u64(d, 136),
    price: u64(d, 144),
    sold: u64(d, 152),
    priv: d[5] === 1,
    expiry: d[4] === 1 ? Number(u64(d, 160)) : null,
  }
}
