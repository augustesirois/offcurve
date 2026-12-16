// What the RPC proxy lets through. Shared by the Vercel function (api/rpc.js) and the dev server (vite.config.ts).
// The key never reaches the browser: the proxy reads HELIUS_RPC_URL on the server and adds it there.

export const PROGRAM_ID = 'AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9' // mainnet

/** The Helius URL, pointed at `net` (the env holds one key, good on both networks). */
export const heliusFor = (url, net = 'mainnet') => url?.replace(/\/\/(devnet|mainnet)\.helius-rpc\.com/, `//${net}.helius-rpc.com`)

// Only what the desk and the landing call. Nothing else gets spent on the key.
const ALLOWED = new Set([
  'getAccountInfo',
  'getBalance',
  'getBlockHeight',
  'getLatestBlockhash',
  'getMinimumBalanceForRentExemption',
  'getMultipleAccounts',
  'getPriorityFeeEstimate',
  'getProgramAccounts',
  'getSignatureStatuses',
  'getSignaturesForAddress',
  'getTokenAccountsByOwner',
  'getTransaction',
  'sendTransaction',
  'simulateTransaction',
])

export const MAX_BODY = 64 * 1024
const MAX_BATCH = 10

/** Why `body` may not go through, or null if it may. */
export function refuse(body) {
  const calls = Array.isArray(body) ? body : [body]
  if (!calls.length || calls.length > MAX_BATCH) return 'too many calls in one request'
  for (const c of calls) {
    if (!c || typeof c !== 'object' || c.jsonrpc !== '2.0' || typeof c.method !== 'string') return 'not a JSON-RPC call'
    if (!ALLOWED.has(c.method)) return `method not allowed: ${c.method}`
    // the one heavy read: only for the desk's own program
    if (c.method === 'getProgramAccounts' && (!Array.isArray(c.params) || c.params[0] !== PROGRAM_ID)) {
      return 'getProgramAccounts is only open for the desk program'
    }
  }
  return null
}

/** A browser on another site may not use the proxy. (Scripts can still call it, but only for the calls above.) */
export function foreignOrigin(origin, host) {
  if (!origin) return false
  try {
    const o = new URL(origin)
    return o.host !== host && o.hostname !== 'localhost' && o.hostname !== '127.0.0.1'
  } catch {
    return true
  }
}
