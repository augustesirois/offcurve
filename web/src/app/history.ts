// What happened to an offer, read back from the chain: every make, take and cancel is a transaction
// that names the offer, the seller and (for a take) the buyer. No server: the RPC keeps the history.
import { Connection, type PublicKey } from '@solana/web3.js'
import { PROGRAM } from './chain'
import { RPC_URL } from '../shared/config'

// Its own connection, one that doesn't sit out rate limits: a public RPC allows web pages only
// a few transaction reads a minute, and web3.js would otherwise wait and retry for many seconds.
const conn = new Connection(RPC_URL, { commitment: 'confirmed', disableRetryOnRateLimit: true })

/** The RPC turned the history read away (429): too many reads for now. */
export class NoHistory extends Error {}
const refused = (e: unknown) => /\b429\b/.test(String((e as Error)?.message ?? e))

export interface Ev {
  sig: string
  time: number // unix seconds
  kind: 'make' | 'take' | 'cancel'
  offer: string
  seller: string
  mint: string
  buyer?: string // take
  amount?: string // make: tokens locked
  price?: string // make: lamports for the whole lot
  qty?: string // take: tokens bought · cancel: tokens sent back
  paid?: string // take: lamports to the seller
  fee?: string // take: lamports to the fee box
  soldOut?: boolean // take: this one bought the last token (worked out after reading)
}

// Transactions never change once confirmed, so what we read is kept, in memory and in the browser.
// v1 could hold soldOut marks worked out for one view and wrong in another: drop it
const STORE = 'offcurve.tx.v2'
try { localStorage.removeItem('offcurve.tx.v1') } catch { /* private mode */ }
const cache = new Map<string, Ev[]>(load())
function load(): [string, Ev[]][] {
  try { return JSON.parse(localStorage.getItem(STORE) ?? '[]') } catch { return [] }
}
let saveTimer = 0
function save() {
  clearTimeout(saveTimer)
  saveTimer = window.setTimeout(() => {
    // only what the chain says: soldOut depends on which events a view looked at, so it is never stored
    const all = [...cache.entries()].map(([k, evs]) => [k, evs.map(({ soldOut: _, ...e }) => e)] as const)
    try { localStorage.setItem(STORE, JSON.stringify(all.slice(-600))) } catch { /* full: memory still works */ }
  }, 300)
}

/** A transaction as the RPC's "json" encoding returns it: the same shape for legacy, v0 and v1. */
interface RawTx {
  blockTime: number | null
  transaction: { message: { accountKeys: string[]; instructions: { programIdIndex: number; accounts: number[]; data: string }[] } }
  meta: {
    err: unknown
    preBalances: number[]
    postBalances: number[]
    preTokenBalances?: { accountIndex: number; uiTokenAmount: { amount: string } }[]
    loadedAddresses?: { writable: string[]; readonly: string[] }
  } | null
}

const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
function unb58(s: string): Uint8Array {
  let n = 0n
  for (const c of s) {
    const i = B58.indexOf(c)
    if (i < 0) return new Uint8Array()
    n = n * 58n + BigInt(i)
  }
  const out: number[] = []
  while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n }
  for (const c of s) { if (c !== '1') break; out.unshift(0) }
  return Uint8Array.from(out)
}

/** One transaction, any version. Web3.js can't decode Solana's v1 transactions (which Phantom now sends),
 *  so this reads the RPC's JSON directly. A 429 is thrown with "429" in its message, for `refused`. */
async function fetchTx(sig: string): Promise<RawTx | null> {
  const r = await fetch(RPC_URL, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getTransaction', params: [sig, { encoding: 'json', maxSupportedTransactionVersion: 1, commitment: 'confirmed' }] }),
  })
  if (r.status === 429) throw new Error('429 Too Many Requests')
  const j = await r.json()
  if (j?.error) throw new Error(`${j.error.code ?? ''} ${j.error.message ?? 'RPC error'}`)
  return j?.result ?? null
}

function parse(sig: string, tx: RawTx): Ev[] {
  const meta = tx.meta
  if (!meta || meta.err) return []
  const msg = tx.transaction.message
  const keys = [...msg.accountKeys, ...(meta.loadedAddresses?.writable ?? []), ...(meta.loadedAddresses?.readonly ?? [])]
  const key = (i: number) => keys[i]
  const delta = (i: number) => BigInt(meta.postBalances[i] ?? 0) - BigInt(meta.preBalances[i] ?? 0)
  const time = tx.blockTime ?? 0
  const program = PROGRAM.toBase58()
  const out: Ev[] = []
  for (const ci of msg.instructions) {
    if (keys[ci.programIdIndex] !== program) continue
    const d = unb58(ci.data)
    const a = ci.accounts
    const v = new DataView(d.buffer, d.byteOffset, d.byteLength)
    if (d[0] === 0 && d.length >= 64) {
      out.push({
        sig, time, kind: 'make', seller: key(a[0]), offer: key(a[1]), mint: key(a[3]),
        amount: v.getBigUint64(8, true).toString(), price: v.getBigUint64(16, true).toString(),
      })
    } else if (d[0] === 1 && d.length >= 24) {
      const buyer = key(a[0])
      const seller = key(a[2])
      const fee = delta(a[7])
      // the seller's balance moves by exactly the price, unless they bought from themselves
      const paid = buyer === seller ? fee * 200n : delta(a[2])
      out.push({
        sig, time, kind: 'take', buyer, offer: key(a[1]), seller, mint: key(a[4]),
        qty: v.getBigUint64(8, true).toString(), paid: paid.toString(), fee: fee.toString(),
      })
    } else if (d[0] === 2) {
      const vault = a[4]
      const back = meta.preTokenBalances?.find((b) => b.accountIndex === vault)?.uiTokenAmount.amount ?? '0'
      out.push({ sig, time, kind: 'cancel', seller: key(a[0]), offer: key(a[1]), mint: key(a[3]), qty: back })
    }
  }
  return out
}

/** The desk's events in the latest `limit` transactions that name `addr`, newest first. */
export async function eventsFor(addr: PublicKey, limit = 40): Promise<Ev[]> {
  try {
    const sigs = await conn.getSignaturesForAddress(addr, { limit })
    const ok = sigs.filter((s) => !s.err)
    // One at a time, newest first, keeping each as it lands: a rate-limited read then costs only itself,
    // and the next call picks up where this one stopped. (In a batch, one refused item sinks them all.)
    const need = ok.map((s) => s.signature).filter((s) => !cache.has(s))
    let stopped: unknown = null
    for (const sig of need) {
      try {
        const tx = await fetchTx(sig)
        if (tx) cache.set(sig, parse(sig, tx))
      } catch (e) {
        // a transaction in a format newer than the RPC can show isn't a desk one: skip it, don't stop
        if (/Transaction version \(\d+\) is not supported/.test(String((e as Error)?.message))) { cache.set(sig, []); continue }
        stopped = e
        break
      }
    }
    if (need.length) save()
    // nothing new could be read at all: say so; otherwise show what we have
    if (stopped && need.length && !cache.has(need[0])) throw stopped
    return ok.flatMap((s) => cache.get(s.signature) ?? [])
  } catch (e) {
    throw refused(e) ? new NoHistory('the RPC refused the history read') : e
  }
}

/** Oldest first. The RPC lists newest first, so within one second the reversed order is the true one. */
export const chrono = (evs: Ev[]) => [...evs].reverse().sort((x, y) => x.time - y.time)

/**
 * Mark the take that bought the last token. Walks each offer from its make; where the make is out of
 * reach, `soldOutNow` (offers known to have nothing left) marks that offer's latest take instead.
 */
export function markSoldOut(given: Ev[], soldOutNow: Set<string> = new Set()): Ev[] {
  // copies: the events are shared with the cache and other views, so marks made here must not leak into them
  const evs = given.map((e) => ({ ...e, soldOut: false }))
  const byOffer = new Map<string, Ev[]>()
  for (const e of evs) byOffer.set(e.offer, [...(byOffer.get(e.offer) ?? []), e])
  for (const [offer, list] of byOffer) {
    const old = chrono(list)
    const make = old.find((e) => e.kind === 'make')
    const takes = old.filter((e) => e.kind === 'take')
    if (make) {
      let left = BigInt(make.amount!)
      for (const t of takes) {
        left -= BigInt(t.qty!)
        if (left <= 0n) { t.soldOut = true; break }
      }
    } else if (takes.length) {
      // a cancel that sent nothing back means it had sold out before
      const emptyCancel = old.some((e) => e.kind === 'cancel' && e.qty === '0')
      if (soldOutNow.has(offer) || emptyCancel) takes[takes.length - 1].soldOut = true
    }
  }
  return evs
}
