// GET /?o=<offer> on the desk, for link-preview bots only (see vercel.json): the desk page with this offer's
// amount, token and price in its preview tags. People get the plain static page and never reach this.
export const config = { runtime: 'edge' }

const PROGRAMS = new Set([
  'FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd', // devnet
  'AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9', // mainnet
])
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
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`)

function fmt(v, dec, maxFrac = 4) {
  const base = 10n ** BigInt(dec)
  const int = v / base
  let fs = dec ? (v % base).toString().padStart(dec, '0') : ''
  let keep = maxFrac
  if (int === 0n && v > 0n) keep = Math.max(maxFrac, fs.search(/[1-9]/) + 3)
  fs = fs.slice(0, keep).replace(/0+$/, '')
  return int.toLocaleString('en-US') + (fs ? '.' + fs : '')
}
/** SOL per whole token, 3 significant digits. */
function each(price, amount, dec) {
  const v = (Number(price) / 1e9) / (Number(amount) / 10 ** dec)
  return new Intl.NumberFormat('en-US', { maximumSignificantDigits: 3 }).format(v)
}

async function rpc(url, method, params) {
  const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) })
  const j = await r.json()
  return j.result
}

async function describe(key) {
  const url = process.env.HELIUS_RPC_URL
  if (!url || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(key)) return null
  const acc = await rpc(url, 'getAccountInfo', [key, { encoding: 'base64' }])
  const v = acc?.value
  if (!v || !PROGRAMS.has(v.owner)) return null
  const d = Uint8Array.from(atob(v.data[0]), (c) => c.charCodeAt(0))
  if (d.length !== 168 || d[0] !== 1) return null
  const dec = d[2]
  const mint = b58(d.slice(40, 72))
  const amount = u64(d, 136)
  const price = u64(d, 144)
  const sold = u64(d, 152)
  let sym = ''
  try {
    const a = await rpc(url, 'getAsset', { id: mint })
    sym = String(a?.content?.metadata?.symbol ?? a?.token_info?.symbol ?? '').replace(/[^\p{L}\p{N}_.-]/gu, '').slice(0, 12)
  } catch { /* no symbol: use the mint */ }
  const tok = sym ? `$${sym}` : `token ${mint.slice(0, 4)}…${mint.slice(-4)}`
  const left = amount - sold
  const title = left === 0n
    ? `Sold out: ${fmt(amount, dec, 2)} ${tok} · offcurve`
    : `${fmt(left, dec, 2)} ${tok} at ${each(price, amount, dec)} SOL each · offcurve`
  const desc = left === 0n
    ? `Every token in this offer found a buyer, at a fixed price, off the curve.`
    : `A fixed-price offer on offcurve: ${fmt(left, dec, 2)} of ${fmt(amount, dec, 2)} ${tok} left, ${fmt(price, 9)} SOL for the lot. Buy all of it or a slice, in one swap, no slippage. Mint ${mint}.`
  return { title, desc }
}

export default async function handler(req) {
  const u = new URL(req.url)
  // the desk page itself: "/" without ?o= is the static page, so this never comes back here
  const page = await fetch(new URL('/', u.origin))
  let html = await page.text()
  try {
    const o = await describe(u.searchParams.get('o') ?? '')
    if (o) {
      const t = esc(o.title)
      const d = esc(o.desc)
      html = html
        .replace(/<title>[^<]*<\/title>/, `<title>${t}</title>`)
        .replace(/(<meta property="og:title" content=")[^"]*/, `$1${t}`)
        .replace(/(<meta name="twitter:title" content=")[^"]*/, `$1${t}`)
        .replace(/(<meta property="og:description" content=")[^"]*/, `$1${d}`)
        .replace(/(<meta name="twitter:description" content=")[^"]*/, `$1${d}`)
        .replace(/(<meta name="description" content=")[^"]*/, `$1${d}`)
    }
  } catch { /* the plain page is a fine preview too */ }
  return new Response(html, { headers: { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'public, max-age=60' } })
}
