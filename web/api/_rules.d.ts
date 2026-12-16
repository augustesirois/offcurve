export const PROGRAM_ID: string
export const MAX_BODY: number
export function refuse(body: unknown): string | null
export function foreignOrigin(origin: string | null | undefined, host: string): boolean
/** The Helius URL, pointed at `net`. */
export function heliusFor(url: string | undefined, net?: string): string | undefined
