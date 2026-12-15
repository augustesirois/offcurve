// GET /?o=<offer> on the desk, for link-preview bots only (see vercel.json): the desk page with this offer's
// amount, token and price in its preview tags, and its own picture (api/offer-image.js).
// People get the plain static page and never reach this.
import { readOffer, fmt, each, short } from './_offer.js'

export const config = { runtime: 'edge' }

const esc = (s) => String(s).replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`)

function words(o) {
  const tok = o.sym ? `$${o.sym}` : `token ${short(o.mint)}`
  const left = o.amount - o.sold
  if (left === 0n) {
    return {
      title: `Sold out: ${fmt(o.amount, o.dec, 2)} ${tok} · offcurve`,
      desc: 'Every token in this offer found a buyer, at a fixed price, off the curve.',
    }
  }
  return {
    title: `${fmt(left, o.dec, 2)} ${tok} at ${each(o.price, o.amount, o.dec)} SOL each · offcurve`,
    desc: `A fixed-price offer on offcurve: ${fmt(left, o.dec, 2)} of ${fmt(o.amount, o.dec, 2)} ${tok} left, ${fmt(o.price, 9)} SOL for the lot. Buy all of it or a slice, in one swap, no slippage. Mint ${o.mint}.`,
  }
}

export default async function handler(req) {
  const u = new URL(req.url)
  // the desk page itself: "/" without ?o= is the static page, so this never comes back here
  const page = await fetch(new URL('/', u.origin))
  let html = await page.text()
  try {
    const o = await readOffer(u.searchParams.get('o'))
    if (o) {
      const { title, desc } = words(o)
      const t = esc(title)
      const d = esc(desc)
      // the picture's address changes with every sale, so a fresh share never shows an old picture
      const img = esc(`${u.origin}/api/offer-image?o=${o.key}&s=${o.sold}`)
      html = html
        .replace(/<title>[^<]*<\/title>/, `<title>${t}</title>`)
        .replace(/(<meta property="og:title" content=")[^"]*/, `$1${t}`)
        .replace(/(<meta name="twitter:title" content=")[^"]*/, `$1${t}`)
        .replace(/(<meta property="og:description" content=")[^"]*/, `$1${d}`)
        .replace(/(<meta name="twitter:description" content=")[^"]*/, `$1${d}`)
        .replace(/(<meta name="description" content=")[^"]*/, `$1${d}`)
        .replace(/(<meta property="og:image" content=")[^"]*/, `$1${img}`)
        .replace(/(<meta name="twitter:image" content=")[^"]*/, `$1${img}`)
    }
  } catch { /* the plain page is a fine preview too */ }
  return new Response(html, { headers: { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'public, max-age=60' } })
}
