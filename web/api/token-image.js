// GET /api/token-image?mint=<mint>: the token's own picture (from its metadata, via Helius DAS), passed through
// our origin so the desk's CSP stays img-src 'self', and the reader's IP never reaches whoever hosts the image.
// Only plain raster images: an SVG served from our origin could run script if opened directly.
import { heliusFor } from './_rules.js'

export const config = { runtime: 'edge' }

const TYPES = new Set(['image/png', 'image/jpeg', 'image/webp', 'image/gif', 'image/avif'])
const MAX = 3 * 1024 * 1024
const none = (maxAge = 3600) =>
  new Response(null, { status: 404, headers: { 'cache-control': `public, max-age=${maxAge}, s-maxage=${maxAge}` } })

async function asset(mint) {
  const env = process.env.HELIUS_RPC_URL
  if (!env) return null
  for (const net of ['mainnet', 'devnet']) {
    const r = await fetch(heliusFor(env, net), {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getAsset', params: { id: mint } }),
    })
    const a = (await r.json().catch(() => null))?.result
    if (a) return a
  }
  return null
}

// ipfs.io and dweb.link stopped serving files to servers (Dec 2026), and most memecoin metadata (pump.fun's
// included) still points at ipfs.io. Any IPFS link is read through gateways that still answer.
const GATEWAYS = ['https://ipfs.filebase.io/ipfs/', 'https://4everland.io/ipfs/', 'https://gateway.pinata.cloud/ipfs/']

/** Where to fetch a metadata link from: IPFS through the gateways above, ar:// through arweave.net,
 *  anything else as is if it's http(s). */
function where(u) {
  if (typeof u !== 'string' || u.length > 2048) return []
  const cid = u.startsWith('ipfs://') ? u.slice(7).replace(/^ipfs\//, '') : u.match(/^https?:\/\/[^/]+\/ipfs\/(.+)$/)?.[1]
  if (cid) return GATEWAYS.map((g) => g + cid)
  if (u.startsWith('ar://')) return ['https://arweave.net/' + u.slice(5)]
  try {
    const x = new URL(u)
    return x.protocol === 'https:' || x.protocol === 'http:' ? [x.href] : []
  } catch {
    return []
  }
}

/** The image link from the token's metadata file, when Helius had none indexed. */
async function imageFromJson(uri) {
  for (const url of where(uri)) {
    const r = await fetch(url, { signal: AbortSignal.timeout(5000) }).catch(() => null)
    if (!r?.ok) continue
    const j = await r.json().catch(() => null)
    if (j && typeof j.image === 'string') return j.image
  }
  return null
}

async function grab(url) {
  const r = await fetch(url, { signal: AbortSignal.timeout(6000), redirect: 'follow' }).catch(() => null)
  if (!r?.ok) return null
  const type = (r.headers.get('content-type') ?? '').split(';')[0].trim().toLowerCase()
  if (!TYPES.has(type)) return null
  if (Number(r.headers.get('content-length') ?? 0) > MAX) return null
  const body = await r.arrayBuffer().catch(() => null)
  if (!body || body.byteLength > MAX || body.byteLength === 0) return null
  return { type, body }
}

export default async function handler(req) {
  const mint = new URL(req.url).searchParams.get('mint') ?? ''
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(mint)) return new Response('not a mint address', { status: 400 })
  try {
    const a = await asset(mint)
    const files = a?.content?.files ?? []
    // Helius's own CDN copy first (fast, always up), then the link the token's metadata gives
    let links = [a?.content?.links?.image, files[0]?.uri]
    if (!links.some(Boolean) && a?.content?.json_uri) links = [await imageFromJson(a.content.json_uri)]
    const tries = [...new Set([files.find((f) => f?.cdn_uri)?.cdn_uri, ...links].flatMap(where))].slice(0, 6)
    for (const url of tries) {
      const got = await grab(url)
      if (!got) continue
      const { type, body } = got
      return new Response(body, {
        headers: {
          'content-type': type,
          'cache-control': 'public, max-age=86400, s-maxage=604800',
          'content-security-policy': "default-src 'none'",
          'x-content-type-options': 'nosniff',
        },
      })
    }
    return none()
  } catch {
    return none(300)
  }
}
