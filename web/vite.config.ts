import { defineConfig, loadEnv, type Plugin } from 'vite'
import { fileURLToPath } from 'node:url'
import { MAX_BODY, foreignOrigin, heliusFor, refuse } from './api/_rules.js'

const root = fileURLToPath(new URL('.', import.meta.url))

/** In dev, /api/rpc does what api/rpc.js does on Vercel: same rules, key added on the server. */
function rpcProxy(upstream: string | undefined): Plugin {
  return {
    name: 'rpc-proxy',
    configureServer(server) {
      server.middlewares.use('/api/rpc', async (req, res) => {
        const send = (status: number, body: string, type = 'application/json') => {
          res.statusCode = status
          res.setHeader('content-type', type)
          res.end(body)
        }
        const fail = (status: number, message: string) =>
          send(status, JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32600, message } }))
        if (req.method !== 'POST') return fail(405, 'POST only')
        if (!upstream) return fail(500, 'set HELIUS_RPC_URL in web/.env.local')
        if (foreignOrigin(req.headers.origin, req.headers.host ?? '')) return fail(403, 'not from this site')
        let text = ''
        for await (const chunk of req) {
          text += chunk
          if (text.length > MAX_BODY) return fail(413, 'request too large')
        }
        let body: unknown
        try {
          body = JSON.parse(text)
        } catch {
          return fail(400, 'not JSON')
        }
        const why = refuse(body)
        if (why) return fail(400, why)
        const r = await fetch(upstream, { method: 'POST', headers: { 'content-type': 'application/json' }, body: text })
        send(r.status, await r.text(), r.headers.get('content-type') ?? 'application/json')
      })
    },
  }
}

/** Link previews need full addresses: __SITE__ in the HTML becomes SITE_URL (e.g. https://example.com), or '' locally. */
function siteUrl(url: string): Plugin {
  return { name: 'site-url', transformIndexHtml: (html) => html.replaceAll('__SITE__', url.replace(/\/$/, '')) }
}

export default defineConfig(({ mode }) => ({
  build: {
    target: 'es2022',
    chunkSizeWarningLimit: 700,
    rollupOptions: {
      input: { main: root + 'index.html', app: root + 'app/index.html', agents: root + 'agents/index.html' },
    },
  },
  define: { 'process.env': {} },
  server: { port: 5195, strictPort: true },
  // '' = also load variables without the VITE_ prefix; those stay on the server and never reach the bundle
  plugins: [rpcProxy(heliusFor(loadEnv(mode, root, '').HELIUS_RPC_URL)), siteUrl(loadEnv(mode, root, '').SITE_URL ?? '')],
}))
