// GET /api/offer-image?o=<offer>: a 1200×630 picture of one offer for link previews (X, Telegram, Discord):
// its ticker, how many tokens are left, the price each and for the lot, and how much has sold.
import { ImageResponse } from '@vercel/og'
import { readOffer, fmt, each, short } from './_offer.js'

export const config = { runtime: 'edge' }

const BLUE = '#2a22ff'
const PAPER = '#edebe5'
const INK = '#0b0b0c'
const MINT = '#19f5a6'
const LILAC = '#d6d4ff'

const LOGO = 'data:image/svg+xml;base64,' + btoa(
  '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16" shape-rendering="crispEdges">' +
  `<path fill="${PAPER}" d="M5 3h6v2H5zM3 5h2v6H3zM11 5h2v6h-2zM5 11h6v2H5z"/><path fill="${MINT}" d="M7 7h2v2H7z"/></svg>`)

/** A tiny element builder: satori takes plain { type, props } objects. */
const h = (type, style, ...children) => ({ type, props: { style: { display: 'flex', ...style }, children: children.flat().filter((c) => c !== null && c !== false) } })
const img = (src, style) => ({ type: 'img', props: { src, style } })

let fonts = null
async function loadFonts(origin) {
  if (!fonts) {
    fonts = Promise.all([
      fetch(new URL('/og-fonts/archivo-900.woff', origin)).then((r) => r.arrayBuffer()),
      fetch(new URL('/og-fonts/departure-mono.woff', origin)).then((r) => r.arrayBuffer()),
    ]).then(([display, mono]) => [
      { name: 'Archivo', data: display, weight: 900, style: 'normal' },
      { name: 'Departure Mono', data: mono, weight: 400, style: 'normal' },
    ]).catch((e) => { fonts = null; throw e })
  }
  return fonts
}

const mono = (size, color = PAPER, extra = {}) => ({ fontFamily: 'Departure Mono', fontSize: size, color, letterSpacing: '0.04em', textTransform: 'uppercase', ...extra })
const tag = (text, bg, fg) => h('div', { ...mono(18, fg), background: bg, padding: '6px 12px' }, text)

/** A label over a big number; the unit sits small beside it so long prices stay on one line. */
function stat(label, value, unit, accent = false) {
  const size = value.length > 11 ? 36 : value.length > 9 ? 42 : 48
  return h('div', { flexDirection: 'column', gap: 10, flex: 1 },
    h('div', mono(18, LILAC), label),
    h('div', { alignItems: 'baseline', gap: 10 },
      h('div', { fontFamily: 'Archivo', fontWeight: 900, fontSize: size, color: accent ? MINT : PAPER, letterSpacing: '-0.02em' }, value),
      unit ? h('div', mono(20, accent ? MINT : PAPER), unit) : null))
}

export function picture(o) {
  const left = o.amount - o.sold
  const out = left === 0n
  const pct = Number((left * 1000n) / o.amount) / 10
  const on = out ? 0 : Math.max(1, Math.round((pct / 100) * 30))
  const ticker = o.sym ? `$${o.sym}` : short(o.mint)
  const big = ticker.length <= 6 ? 168 : ticker.length <= 9 ? 132 : 104
  const ends = o.expiry ? new Date(o.expiry * 1000).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', timeZone: 'UTC' }) : null
  const expired = o.expiry !== null && o.expiry <= Date.now() / 1000

  return h('div', { width: 1200, height: 630, background: BLUE, padding: 60, flexDirection: 'column', justifyContent: 'space-between', position: 'relative' },
    // top: brand and tags
    h('div', { justifyContent: 'space-between', alignItems: 'center' },
      h('div', { alignItems: 'center', gap: 16 }, img(LOGO, { width: 48, height: 48 }), h('div', mono(26, PAPER, { textTransform: 'none', letterSpacing: 0 }), 'offcurve')),
      h('div', { gap: 10 },
        o.network === 'devnet' ? tag('Devnet', MINT, INK) : null,
        o.priv ? tag('Private', PAPER, INK) : null,
        ends ? tag(expired ? 'Ended' : `Ends ${ends}`, 'transparent', PAPER) : null,
      )),
    // middle: what is for sale
    h('div', { flexDirection: 'column', gap: 6 },
      h('div', mono(22, MINT), out ? 'Sold out · fixed price' : 'For sale · fixed price'),
      h('div', { alignItems: 'center', justifyContent: 'space-between' },
        h('div', { fontFamily: 'Archivo', fontWeight: 900, fontSize: out ? Math.round(big * 0.75) : big, color: out ? 'rgba(237,235,229,0.55)' : PAPER, letterSpacing: '-0.045em', lineHeight: 0.95 }, ticker),
        out ? h('div', { transform: 'rotate(-6deg)', border: `6px solid ${MINT}`, padding: '6px 22px', ...mono(56, MINT) }, 'Sold out') : null),
      h('div', mono(20, LILAC, { textTransform: 'none' }), o.sym ? `mint ${short(o.mint)}` : 'no ticker set · mint shown')),
    // numbers
    h('div', { flexDirection: 'column', gap: 22 },
      h('div', { gap: 40 },
        stat(out ? 'Tokens sold' : 'Tokens left', out ? fmt(o.amount, o.dec, 2) : fmt(left, o.dec, 2)),
        stat('Price each', each(o.price, o.amount, o.dec), 'SOL', true),
        stat('For the lot', fmt(o.price, 9), 'SOL')),
      h('div', { alignItems: 'center', gap: 18 },
        h('div', { gap: 5 }, Array.from({ length: 30 }, (_, i) => h('div', { width: 22, height: 14, background: i < on ? MINT : 'rgba(237,235,229,0.22)' }))),
        h('div', mono(18, PAPER), out ? 'Sold out' : `${pct}% left`))),
    // bottom line
    h('div', { justifyContent: 'space-between' },
      h('div', mono(18, LILAC), 'No curve · no slippage · buy all or a slice'),
      h('div', mono(18, MINT, { textTransform: 'none' }), 'desk.offcurve.trade')),
  )
}

export default async function handler(req) {
  const u = new URL(req.url)
  let o = null
  try { o = await readOffer(u.searchParams.get('o')) } catch { /* the site's own picture below */ }
  if (!o) return Response.redirect(new URL('/og.jpg', u.origin), 302)
  return new ImageResponse(picture(o), {
    width: 1200,
    height: 630,
    fonts: await loadFonts(u.origin),
    headers: { 'cache-control': 'public, max-age=86400, immutable' },
  })
}
