// The hosted offcurve MCP: stateless Streamable HTTP, one fresh server per request.
// Read and build only; it never signs or sends.
import { WebStandardStreamableHTTPServerTransport } from '@modelcontextprotocol/sdk/server/webStandardStreamableHttp.js'
import { createServer } from './tools.mjs'

const MAX_BODY = 64 * 1024
const CORS = {
  'access-control-allow-origin': '*',
  'access-control-allow-methods': 'POST, GET, DELETE, OPTIONS',
  'access-control-allow-headers': 'content-type, accept, mcp-protocol-version, mcp-session-id, last-event-id',
  'access-control-expose-headers': 'mcp-session-id, mcp-protocol-version',
}
const withCors = (res) => {
  const h = new Headers(res.headers)
  for (const [k, v] of Object.entries(CORS)) h.set(k, v)
  h.set('cache-control', 'no-store')
  return new Response(res.body, { status: res.status, headers: h })
}
const rpcError = (status, message) => withCors(new Response(
  JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32000, message } }),
  { status, headers: { 'content-type': 'application/json' } }))

export async function handle(req) {
  if (req.method === 'OPTIONS') return withCors(new Response(null, { status: 204 }))
  // A person who opens the address in a browser gets the page that explains it.
  // MCP clients ask for text/event-stream or JSON, never text/html.
  if (req.method === 'GET' && (req.headers.get('accept') || '').includes('text/html')) {
    return new Response(null, { status: 302, headers: { location: '/agents', 'cache-control': 'no-store' } })
  }
  if (req.method !== 'POST') return rpcError(405, 'This MCP server is stateless: send JSON-RPC with POST.')
  const text = await req.text()
  if (text.length > MAX_BODY) return rpcError(413, 'Request too large')
  const transport = new WebStandardStreamableHTTPServerTransport({ sessionIdGenerator: undefined, enableJsonResponse: true })
  const server = createServer({ hosted: true })
  await server.connect(transport)
  try {
    const res = await transport.handleRequest(new Request(req.url, { method: 'POST', headers: req.headers, body: text }))
    return withCors(res)
  } finally {
    server.close().catch(() => {})
  }
}
