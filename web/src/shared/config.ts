// One place for the addresses and links the pages use.
// Mainnet since Dec 16. Devnet was FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd.
export const PROGRAM_ID = 'AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9'
export const CLUSTER = 'mainnet' as 'mainnet' | 'devnet'
// Our own /api/rpc, which forwards to Helius and adds the key on the server (api/rpc.js),
// so the key is never in the page. VITE_RPC_URL can point somewhere else for a one-off test.
export const RPC_URL: string = import.meta.env.VITE_RPC_URL ?? new URL('/api/rpc', location.origin).href
// The desk app. In production this is app.<domain>; locally it is /app/.
export const APP_URL: string = import.meta.env.VITE_APP_URL ?? '/app/'
// The landing page, from the app. In production this is the bare domain.
export const LANDING_URL: string = import.meta.env.VITE_LANDING_URL ?? '/'
// The public repo: the program, the proofs and this site.
export const REPO_URL: string = import.meta.env.VITE_REPO_URL ?? 'https://github.com/augustesirois/offcurve'
export const BRAND = 'offcurve'
