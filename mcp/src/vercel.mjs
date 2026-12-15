// Vercel entry for the hosted MCP (bundled to one file by `npm run bundle`).
import { handle } from './http.mjs'

export const POST = handle
export const GET = handle
export const DELETE = handle
export const OPTIONS = handle
