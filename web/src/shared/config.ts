// One place for the addresses and links the pages use.
export const PROGRAM_ID = 'FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd'
export const CLUSTER = 'devnet'
export const RPC_URL: string = import.meta.env.VITE_RPC_URL ?? 'https://api.devnet.solana.com'
// The desk app. In production this is app.<domain>; locally it is /app/.
export const APP_URL: string = import.meta.env.VITE_APP_URL ?? '/app/'
// The landing page, from the app. In production this is the bare domain.
export const LANDING_URL: string = import.meta.env.VITE_LANDING_URL ?? '/'
// The public repo, once it exists.
export const REPO_URL: string = import.meta.env.VITE_REPO_URL ?? ''
export const BRAND = 'offcurve'
