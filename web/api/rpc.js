// POST /api/rpc: forwards the desk's Solana JSON-RPC calls to Helius, adding the key on the server.
import { MAX_BODY, foreignOrigin, heliusFor, refuse } from './_rules.js'

export const config = { runtime: 'edge' }

const json = (status, body) =>
  new Response(JSON.stringify(body), { status, headers: { 'content-type': 'application/json', 'cache-control': 'no-store' } })
const fail = (status, message) => json(status, { jsonrpc: '2.0', id: null, error: { code: -32600, message } })

export default async function handler(req) {
  if (req.method !== 'POST') return fail(405, 'POST only')
  const upstream = heliusFor(process.env.HELIUS_RPC_URL)
  if (!upstream) return fail(500, 'the RPC is not set up')
  if (foreignOrigin(req.headers.get('origin'), new URL(req.url).host)) return fail(403, 'not from this site')

  const text = await req.text()
  if (text.length > MAX_BODY) return fail(413, 'request too large')
  let body
  try {
    body = JSON.parse(text)
  } catch {
    return fail(400, 'not JSON')
  }
  const why = refuse(body)
  if (why) return fail(400, why)

  const res = await fetch(upstream, { method: 'POST', headers: { 'content-type': 'application/json' }, body: text })
  // pass Helius's answer through as is (429s included, so the app's back-off still works)
  return new Response(res.body, {
    status: res.status,
    headers: { 'content-type': res.headers.get('content-type') ?? 'application/json', 'cache-control': 'no-store' },
  })
}
