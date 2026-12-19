import './polyfill'
import '../shared/tokens.css'
import './app.css'
import gsap from 'gsap'
import { ScrambleTextPlugin } from 'gsap/ScrambleTextPlugin'
import { PublicKey, type Keypair, type Transaction } from '@solana/web3.js'
import {
  conn, cost, fee, fetchOffers, fetchOffer, tokenInfo, holdings, makeTx, takeTx, cancelTx, sweepable, sweepTx,
  testTokenTx, explain, OFFER_LEN, FEE_WALLET, DEVNET, type Offer, type TokenInfo, type Holding,
} from './chain'
import { getAssociatedTokenAddressSync } from '@solana/spl-token'
import { wallets } from './wallet'
import { eventsFor, markSoldOut, chrono, NoHistory, type Ev } from './history'
import { LANDING_URL } from '../shared/config'
import { launchBar } from '../shared/launch'

gsap.registerPlugin(ScrambleTextPlugin)

const $ = <T extends Element = HTMLElement>(s: string, r: ParentNode = document) => r.querySelector(s) as T
const $$ = <T extends Element = HTMLElement>(s: string, r: ParentNode = document) => [...r.querySelectorAll(s)] as T[]
const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches

// ───────── numbers ─────────
const esc = (s: string) => s.replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`)
const short = (k: PublicKey | string) => {
  const s = typeof k === 'string' ? k : k.toBase58()
  return `${s.slice(0, 4)}…${s.slice(-4)}`
}

/** Base units → a readable number, rounded to at most `maxFrac` decimals (more for tiny amounts, so they
 *  never show as 0). */
function fmtUnits(v: bigint, dec: number, maxFrac = 4): string {
  const base = 10n ** BigInt(dec)
  const fs0 = dec ? (v % base).toString().padStart(dec, '0') : ''
  let keep = Math.min(maxFrac, dec)
  if (v < base && v > 0n) keep = Math.min(dec, Math.max(keep, fs0.search(/[1-9]/) + 3))
  const step = 10n ** BigInt(dec - keep)
  const r = ((v + step / 2n) / step) * step // round half up at the last digit shown
  const int = r / base
  const fs = dec ? (r % base).toString().padStart(dec, '0').slice(0, keep).replace(/0+$/, '') : ''
  return int.toLocaleString('en-US') + (fs ? '.' + fs : '')
}
const sol = (l: bigint, maxFrac = 4) => fmtUnits(l, 9, maxFrac)
/** A token amount the way the amount boxes show it: 424,312.19. Commas, at most 2 decimals, rounded down,
 *  so a box never shows more than there is. Amounts under 0.01 keep their first digits so they don't read 0. */
function boxUnits(v: bigint, dec: number): string {
  const base = 10n ** BigInt(dec)
  let keep = Math.min(2, dec)
  if (v < base / 100n && v > 0n) keep = Math.min(dec, (v % base).toString().padStart(dec, '0').search(/[1-9]/) + 2)
  const step = 10n ** BigInt(dec - keep)
  const d = (v / step) * step
  const fs = dec ? (d % base).toString().padStart(dec, '0').slice(0, keep).replace(/0+$/, '') : ''
  return (d / base).toLocaleString('en-US') + (fs ? '.' + fs : '')
}

/**
 * One rule, the one the page itself shows numbers in: a dot is the decimal point, and commas only group
 * thousands ("1,000", "66,667", "1,000,000.5"). Anything else with a comma ("2,5") is refused with
 * NUMBER_RULE, never guessed.
 */
function normalize(s: string): string | null {
  const t = s.trim().replace(/[_\s]/g, '')
  if (!t.includes(',')) return t
  return /^\d{1,3}(,\d{3})+(\.\d*)?$/.test(t) ? t.replace(/,/g, '') : null
}
const NUMBER_RULE = 'Use a dot for decimals (2.5). Commas only group thousands (1,000).'
const badComma = (s: string) => s.includes(',') && normalize(s) === null

/** A typed number as a fraction [num, den], with no limit on decimals; null if it isn't one. */
function parseFrac(s: string): [bigint, bigint] | null {
  const t = normalize(s)
  if (t === null || !/^\d*\.?\d*$/.test(t) || t === '' || t === '.') return null
  const [i, f = ''] = t.split('.')
  return [BigInt((i || '0') + f), 10n ** BigInt(f.length)]
}
const WSOL = 'So11111111111111111111111111111111111111112'

/** A typed number → base units, or null if it isn't one (or has more decimals than the token). */
function parseUnits(s: string, dec: number): bigint | null {
  const t = normalize(s)
  if (t === null) return null
  if (!/^\d*\.?\d*$/.test(t) || t === '' || t === '.') return null
  const [i, f = ''] = t.split('.')
  if (f.length > dec) return null
  return BigInt(i || '0') * 10n ** BigInt(dec) + BigInt((f + '0'.repeat(dec)).slice(0, dec) || '0')
}

const sig3 = new Intl.NumberFormat('en-US', { maximumSignificantDigits: 3 })
/** SOL for one whole token, for show only. */
const each = (price: bigint, amount: bigint, dec: number) =>
  sig3.format((Number(price) / 1e9) / (Number(amount) / 10 ** dec))

function timeLeft(expiry: number): string {
  const s = Math.floor(expiry - Date.now() / 1000)
  if (s <= 0) return 'expired'
  if (s < 3600) return `${Math.ceil(s / 60)}m left`
  if (s < 86400 * 2) return `${Math.floor(s / 3600)}h ${Math.floor((s % 3600) / 60)}m left`
  return `${Math.floor(s / 86400)}d left`
}
const expired = (o: Offer) => o.expiry !== null && o.expiry <= Date.now() / 1000
/** Nothing left to buy. The offer stays open until its seller closes it and takes the rent back. */
const soldOut = (o: Offer) => o.sold >= o.amount
function ago(t: number): string {
  const s = Math.max(0, Date.now() / 1000 - t)
  if (s < 60) return 'just now'
  if (s < 3600) return `${Math.floor(s / 60)}m ago`
  if (s < 86400) return `${Math.floor(s / 3600)}h ago`
  if (s < 86400 * 7) return `${Math.floor(s / 86400)}d ago`
  return new Date(t * 1000).toLocaleDateString('en-GB', { day: 'numeric', month: 'short' })
}

const explorer = (kind: 'address' | 'tx', k: string) => `https://explorer.solana.com/${kind}/${k}${DEVNET ? '?cluster=devnet' : ''}`
const offerUrl = (k: PublicKey | string) =>
  `${location.origin}${location.pathname}?o=${typeof k === 'string' ? k : k.toBase58()}`

// ───────── a pixel face for every mint ─────────
const picCache = new Map<string, string>()
/** The token's own picture, from /api/token-image. Each <img data-pic> starts as the pixel icon and swaps
 *  to the real picture once it has loaded, so a token without one, or a slow host, never shows a broken image. */
const realPics = new Map<string, Promise<string | null>>()
function realPic(mint: string): Promise<string | null> {
  let p = realPics.get(mint)
  if (!p) {
    p = new Promise((done) => {
      const im = new Image()
      const src = `/api/token-image?mint=${mint}`
      im.onload = () => done(im.naturalWidth > 0 ? src : null)
      im.onerror = () => done(null)
      im.src = src
    })
    realPics.set(mint, p)
  }
  return p
}
function upgradePics(root: ParentNode = document) {
  root.querySelectorAll<HTMLImageElement>('img[data-pic]:not([data-pic-done])').forEach((img) => {
    img.dataset.picDone = '1'
    realPic(img.dataset.pic!).then((src) => {
      if (!src) return
      img.src = src
      img.classList.add('is-real')
    })
  })
}
// pages are drawn with innerHTML in many places: catch every new token picture as it appears
new MutationObserver(() => upgradePics()).observe(document.body, { childList: true, subtree: true })

function tokenPic(mint: PublicKey): string {
  const k = mint.toBase58()
  const hit = picCache.get(k)
  if (hit) return hit
  const b = mint.toBytes()
  const c = document.createElement('canvas')
  c.width = c.height = 7
  const g = c.getContext('2d')!
  g.fillStyle = '#e3e0d8'
  g.fillRect(0, 0, 7, 7)
  const colors = ['#2a22ff', '#19f5a6', '#0b0b0c']
  const main = colors[b[0] % 3]
  for (let y = 0; y < 5; y++) {
    for (let x = 0; x < 3; x++) {
      const v = b[1 + y * 3 + x]
      if (v % 2 === 0) continue
      g.fillStyle = v % 7 === 1 ? colors[(b[0] + 1) % 3] : main
      g.fillRect(1 + x, 1 + y, 1, 1)
      g.fillRect(5 - x, 1 + y, 1, 1)
    }
  }
  const url = c.toDataURL()
  picCache.set(k, url)
  return url
}

// ───────── motion ─────────
// Things glide in smoothly. The pixel feel comes from a quick flicker as they appear,
// not from moving in jumps: a stepped move looks like a slow computer.
// Big headlines don't flicker; they just fade in.
const flicker = (p: number) => (p < 0.25 ? 0 : p < 0.5 ? 1 : p < 0.75 ? 0.35 : 1)
const HEADLINE = '.title, .offer__title'
function enter(targets: Element[], y = 14, stagger = 0.05) {
  if (reduced || !targets.length) return
  gsap.fromTo(targets, { y }, { y: 0, duration: 0.8, ease: 'expo.out', stagger, overwrite: 'auto' })
  targets.forEach((t, i) => {
    const big = t.matches(HEADLINE)
    gsap.fromTo(t, { opacity: 0 }, { opacity: 1, duration: big ? 0.5 : 0.24, ease: big ? 'power2.out' : flicker, delay: i * stagger, overwrite: 'auto' })
  })
}

// ───────── toast & burst ─────────
const toastEl = $('[data-toast]')
const toastText = $('[data-toast-text]')
let toastTimer = 0
function toast(html: string, kind: 'busy' | 'ok' | 'err' = 'busy', ms = 0) {
  clearTimeout(toastTimer)
  toastEl.hidden = false
  toastEl.classList.toggle('is-err', kind === 'err')
  toastEl.classList.toggle('is-ok', kind === 'ok')
  toastText.innerHTML = html
  gsap.fromTo(toastEl, { y: 16, opacity: 0 }, { y: 0, opacity: 1, duration: 0.5, ease: 'expo.out', overwrite: true })
  if (ms) toastTimer = window.setTimeout(hideToast, ms)
}
function hideToast() {
  gsap.to(toastEl, { y: 16, opacity: 0, duration: 0.22, ease: 'power2.in', onComplete: () => { toastEl.hidden = true } })
}

const burstCv = $<HTMLCanvasElement>('.burst')
const bg = burstCv.getContext('2d')!
interface Px { x: number; y: number; vx: number; vy: number; s: number; c: string; life: number }
let pxs: Px[] = []
function burst(from: Element) {
  if (reduced) return
  const r = from.getBoundingClientRect()
  const dpr = Math.min(devicePixelRatio, 2)
  burstCv.width = innerWidth * dpr
  burstCv.height = innerHeight * dpr
  bg.setTransform(dpr, 0, 0, dpr, 0, 0)
  const cx = r.left + r.width / 2
  const cy = r.top + r.height / 2
  const colors = ['#2a22ff', '#19f5a6', '#0b0b0c', '#8d88ff']
  for (let i = 0; i < 90; i++) {
    const a = Math.random() * Math.PI * 2
    const v = 4 + Math.random() * 11
    pxs.push({ x: cx, y: cy, vx: Math.cos(a) * v, vy: Math.sin(a) * v - 5, s: [6, 9, 12][i % 3], c: colors[i % 4], life: 1 })
  }
  gsap.ticker.add(drawBurst)
}
function drawBurst() {
  bg.clearRect(0, 0, innerWidth, innerHeight)
  const k = gsap.ticker.deltaRatio(60)
  for (const p of pxs) {
    p.x += p.vx * k
    p.y += p.vy * k
    p.vy += 0.55 * k
    p.vx *= 0.97 ** k
    p.life -= 0.016 * k
    bg.globalAlpha = p.life > 0.3 ? 1 : p.life / 0.3
    bg.fillStyle = p.c
    const g = 3
    bg.fillRect(Math.round(p.x / g) * g, Math.round(p.y / g) * g, p.s, p.s)
  }
  pxs = pxs.filter((p) => p.life > 0 && p.y < innerHeight + 40)
  if (!pxs.length) {
    gsap.ticker.remove(drawBurst)
    bg.clearRect(0, 0, innerWidth, innerHeight)
  }
}

/** Sign and send, with the toast following along. Returns the signature, or null if it didn't happen. */
async function run(label: string, build: () => Promise<{ tx: Transaction; extra?: Keypair[] }>): Promise<string | null> {
  if (!wallets.publicKey) {
    openWallets()
    return null
  }
  try {
    const { tx, extra } = await build()
    const sig = await wallets.send(tx, extra ?? [], (s) => toast(`${label} · ${s}…`))
    toast(`${label} · done. <a href="${explorer('tx', sig)}" target="_blank" rel="noopener">See it ↗</a>`, 'ok', 7000)
    refreshBalance()
    return sig
  } catch (e) {
    console.warn(e)
    toast(esc(explain(e)), 'err', 7000)
    return null
  }
}

// ───────── wallet ─────────
const walletBtn = $<HTMLButtonElement>('[data-wallet]')
const modal = $<HTMLDialogElement>('[data-modal="wallets"]')
let balance: bigint | null = null

function paintWallet() {
  const pk = wallets.publicKey
  walletBtn.classList.toggle('is-on', !!pk)
  walletBtn.innerHTML = pk
    ? `${short(pk)}${balance !== null ? ` · <span class="bal">${sol(balance, 3)} SOL</span>` : ''}`
    : 'Connect wallet'
}

async function refreshBalance() {
  const pk = wallets.publicKey
  const b = pk ? await conn.getBalance(pk).then(BigInt, () => null) : null
  if (!wallets.publicKey?.equals(pk ?? PublicKey.default)) return // switched while it loaded
  balance = b
  paintWallet()
}

function openWallets() {
  const box = $('[data-wallets]')
  const pk = wallets.publicKey
  const rows: string[] = []
  if (pk && wallets.wallet) {
    rows.push(`<div class="note note--ink mono">Connected: ${esc(wallets.wallet.name)} · ${short(pk)}${
      balance !== null && balance < 10_000_000n ? (DEVNET ? ' · low on SOL, try the faucet below' : ' · low on SOL') : ''}</div>`)
    rows.push(`<button class="wal" data-disconnect><span>Disconnect</span><span>bye</span></button>`)
  } else if (!wallets.list.length) {
    rows.push(`<p class="muted">No Solana wallet found in this browser. Install one, then come back:</p>`)
    for (const [n, u] of [['Phantom', 'https://phantom.com'], ['Solflare', 'https://solflare.com'], ['Backpack', 'https://backpack.app']]) {
      rows.push(`<a class="wal" href="${u}" target="_blank" rel="noopener"><span>${n}</span><span>get ↗</span></a>`)
    }
  } else {
    wallets.list.forEach((w, i) => {
      rows.push(`<button class="wal" data-w="${i}"><img src="${esc(w.icon)}" alt="" /><span>${esc(w.name)}</span><span>connect</span></button>`)
    })
  }
  box.innerHTML = rows.join('')
  $$('[data-w]', box).forEach((b) =>
    b.addEventListener('click', async () => {
      const w = wallets.list[Number(b.dataset.w)]
      try {
        toast(`Opening ${esc(w.name)}…`)
        await wallets.connect(w)
        modal.close()
        toast(`Connected · ${short(wallets.publicKey!)}`, 'ok', 2500)
      } catch (e) {
        toast(esc(explain(e)), 'err', 5000)
      }
    }),
  )
  $('[data-disconnect]', box)?.addEventListener('click', async () => {
    await wallets.disconnect()
    modal.close()
  })
  if (!modal.open) modal.showModal()
  if (!reduced) enter($$('.modal__in'), 20)
}

walletBtn.addEventListener('click', openWallets)
$('[data-close]', modal).addEventListener('click', () => modal.close())
modal.addEventListener('click', (e) => { if (e.target === modal) modal.close() })
// fires on every wallet list change too, not only an account switch: forget wallet A only when it really changes
let walletKey = wallets.publicKey?.toBase58() ?? ''
wallets.onChange(() => {
  const k = wallets.publicKey?.toBase58() ?? ''
  if (k !== walletKey) {
    walletKey = k
    heard = null
    alertsFor = ''
    watchingSince = Math.floor(Date.now() / 1000) - 5
    resetSell()
    poll()
  }
  paintWallet()
  refreshBalance()
  paintFeeBox()
  render()
})

// ───────── routing ─────────
type View = 'offers' | 'sell' | 'mine' | 'alerts' | 'offer'
let view: View = 'offers'

function route(): View {
  if (new URLSearchParams(location.search).get('o')) return 'offer'
  const h = location.hash.slice(1)
  return h === 'sell' || h === 'mine' || h === 'alerts' ? h : 'offers'
}

function moveInk(animate = true) {
  const on = $(`.tabs a[data-tab="${view}"]`)
  $$('.tabs a').forEach((a) => a.classList.toggle('is-on', a === on))
  const ink = $('.tabs__ink')
  if (!on) {
    gsap.to(ink, { width: 0, duration: 0.2 })
    return
  }
  const p = on.parentElement!.getBoundingClientRect()
  const r = on.getBoundingClientRect()
  gsap.to(ink, { x: r.left - p.left - 3, width: r.width, duration: animate && !reduced ? 0.55 : 0, ease: 'expo.out' })
}

function show(v: View) {
  view = v
  $$('[data-view]').forEach((s) => (s.hidden = s.dataset.view !== v))
  moveInk()
  const sec = $(`[data-view="${v}"]`)
  if (!reduced) {
    enter($$('.label, .title, .lede, .filters, .back', sec))
  }
}

// links inside the app that change only the query or hash stay in the page
document.addEventListener('click', (e) => {
  const a = (e.target as Element).closest('a')
  if (!a || a.target === '_blank' || e.metaKey || e.ctrlKey) return
  const u = new URL(a.href, location.href)
  if (u.origin !== location.origin || u.pathname !== location.pathname) return
  e.preventDefault()
  // the full path: a bare "#sell" here would keep an offer page's ?o= and land back on the offer
  history.pushState(null, '', u.pathname + u.search + u.hash)
  render()
  scrollTo({ top: 0 })
})
addEventListener('popstate', render)
addEventListener('hashchange', render)
addEventListener('resize', () => moveInk(false))

function render() {
  const v = route()
  const changed = v !== view || !document.body.dataset.ready
  document.body.dataset.ready = '1'
  if (changed) show(v)
  else moveInk(false)
  if (v === 'offers') renderOffers()
  if (v === 'mine') renderMine()
  if (v === 'sell') renderSell()
  if (v === 'alerts') renderAlerts()
  if (v === 'offer') renderOffer()
}

// ───────── offers ─────────
let offers: Offer[] | null = null
let loading: Promise<Offer[]> | null = null
let filter: 'all' | 'public' | 'me' | 'far' = 'all'

let offersAt = 0
async function loadOffers(force = false): Promise<Offer[]> {
  // older than 15 s: read again, so a tab doesn't show what was left before someone bought
  if (offers && !force && Date.now() - offersAt < 15_000) return offers
  if (!loading) {
    loading = fetchOffers()
      .then((list) => { offersAt = Date.now(); return (offers = list) })
      .finally(() => (loading = null))
  }
  return loading
}

function skeletons(el: HTMLElement, n = 3) {
  el.innerHTML = Array.from({ length: n }, () => '<div class="skeleton"></div>').join('')
}

function fillBar(o: Offer) {
  const left = Number(o.amount - o.sold) / Number(o.amount)
  const on = soldOut(o) ? 0 : Math.max(1, Math.round(left * 24))
  return `<div class="fill" aria-label="${Math.round(left * 100)}% left">${Array.from({ length: 24 }, (_, i) => `<i class="${i < on ? 'on' : ''}"></i>`).join('')}</div>`
}

function tags(o: Offer) {
  const me = wallets.publicKey
  const t: string[] = []
  if (me && o.seller.equals(me)) t.push('<span class="tag tag--ink">Yours</span>')
  if (soldOut(o)) return t.join('') // the stamp (cards) and the title (offer page) say it
  if (o.taker) t.push(me && o.taker.equals(me) ? '<span class="tag tag--mint">For you</span>' : '<span class="tag">Private</span>')
  if (o.expiry !== null) t.push(expired(o) ? '<span class="tag">Expired</span>' : `<span class="tag tag--blue">${timeLeft(o.expiry)}</span>`)
  if (o.sold > 0n) t.push('<span class="tag">Partly sold</span>')
  return t.join('')
}

/** Past this many times the market price an offer goes to the Danger zone, out of All and Open to anyone. */
const FAR_OVER = 10
/** How many times the market price each offer asks, by offer key; only offers whose token has a market price. */
async function timesMarket(list: Offer[]): Promise<Map<string, number>> {
  const mints = [...new Set(list.map((o) => o.mint.toBase58()))]
  const prices = new Map((await Promise.all(mints.map(async (m) => [m, await marketPrice(m)] as const))))
  const out = new Map<string, number>()
  for (const o of list) {
    const m = prices.get(o.mint.toBase58())
    if (!m?.price || !m.sol || o.amount === 0n) continue
    out.set(o.key.toBase58(), Number(o.price) / 1e9 / (Number(o.amount) / 10 ** o.decimals) / m.sol)
  }
  return out
}
const timesText = (x: number) => `${x >= 1000 ? Math.round(x).toLocaleString('en-US') : x >= 100 ? Math.round(x) : x.toFixed(1).replace(/\.0$/, '')}× market`

function card(o: Offer, info: TokenInfo | null, cta = 'Open offer', far?: number) {
  const dec = o.decimals
  const left = o.amount - o.sold
  const sym = info?.symbol ?? short(o.mint)
  const out = soldOut(o)
  const mine = !!(wallets.publicKey && o.seller.equals(wallets.publicKey))
  const go = out ? (mine ? 'Collect your rent' : 'See how it went') : cta
  return `
  <a class="card${out ? ' card--sold' : ''}" href="?o=${o.key.toBase58()}">
    <div class="card__top">
      <div class="card__id">
        <img class="tok__pic" src="${tokenPic(o.mint)}" data-pic="${o.mint.toBase58()}" alt="" />
        <div><div class="card__sym" title="$${esc(sym)}">$${esc(sym)}</div><span class="tok__mint mono" title="${o.mint.toBase58()}">mint ${short(o.mint)}</span></div>
      </div>
      <div class="card__tags mono">${far ? `<span class="tag tag--far">${timesText(far)}</span>` : ''}${tags(o)}</div>
    </div>
    ${fillBar(o)}
    <dl class="card__rows mono">
      <div><dt>Left</dt><dd>${out ? 'none' : `${fmtUnits(left, dec, 2)} <span class="muted">of ${fmtUnits(o.amount, dec, 2)}</span>`}</dd></div>
      <div><dt>Each</dt><dd>${each(o.price, o.amount, dec)} SOL</dd></div>
      <div>${out ? `<dt>Went for</dt><dd>${sol(o.price)} SOL</dd>` : `<dt>All that's left</dt><dd>${sol(cost(left, o.price, o.amount))} SOL</dd>`}</div>
      <div><dt>Seller</dt><dd>${short(o.seller)}</dd></div>
    </dl>
    ${out ? '<span class="stamp" aria-hidden="true">Sold out</span>' : ''}
    <div class="card__go mono"><span>${go}</span><span>→</span></div>
  </a>`
}

async function paintCards(el: HTMLElement, list: Offer[], empty: string, cta?: string, far?: Map<string, number>) {
  if (!list.length) {
    el.innerHTML = empty
    return
  }
  const infos = await Promise.all(list.map((o) => tokenInfo(o.mint).catch(() => null)))
  el.innerHTML = list.map((o, i) => card(o, infos[i], cta, far?.get(o.key.toBase58()))).join('')
  if (!reduced) {
    enter($$('.card', el), 18, 0.04)
    const stamps = $$('.stamp', el)
    if (stamps.length) gsap.from(stamps, { scale: 2.2, opacity: 0, duration: 0.5, ease: 'back.out(2)', delay: 0.35, stagger: 0.06 })
  }
}

async function renderOffers(force = false) {
  const el = $('[data-list="offers"]')
  if (!offers || force) skeletons(el)
  try {
    const all = await loadOffers(force)
    const me = wallets.publicKey
    // private offers travel by link: the list shows only the ones for you, or yours
    const forMe = (o: Offer) => !!(me && o.taker?.equals(me))
    const mine = (o: Offer) => !!(me && o.seller.equals(me))
    // offers asking FAR_OVER× the market or more live in the Danger zone, so the main lists stay sane;
    // a seller still sees their own in All, and a private offer for you stays in For me
    const times = await timesMarket(all.filter((o) => !soldOut(o)))
    const isFar = (o: Offer) => (times.get(o.key.toBase58()) ?? 0) >= FAR_OVER
    const visible = (o: Offer) => !o.taker || forMe(o) || mine(o)
    const show = (o: Offer) =>
      filter === 'public' ? !o.taker && !isFar(o)
        : filter === 'me' ? forMe(o)
        : filter === 'far' ? visible(o) && isFar(o)
        : visible(o) && (!isFar(o) || mine(o))
    const rank = (o: Offer) => (soldOut(o) ? 2 : expired(o) ? 1 : 0)
    const list = all.filter(show).sort((a, b) => rank(a) - rank(b))
    const farCount = all.filter((o) => visible(o) && isFar(o) && !soldOut(o) && !expired(o)).length
    $('[data-far-count]').textContent = farCount ? ` · ${farCount}` : ''
    $('[data-count]').textContent = `/// ${all.filter((o) => !soldOut(o)).length}`
    $('[data-far-note]').hidden = filter !== 'far'
    const empty = filter === 'me'
      ? ['Nothing for you yet.', 'When someone makes a private offer for your wallet, it shows up here.']
      : filter === 'far'
        ? ['Nothing in here.', `No offer is asking ${FAR_OVER}× the market price or more right now.`]
        : ['Quiet desk.', 'No open offers right now. Be the first: lock a bag, share the link, see who bites.']
    await paintCards(el, list, `
      <div class="empty">
        <h3>${empty[0]}</h3>
        <p>${empty[1]}</p>
        <a class="btn" href="./#sell">Make an offer <span class="btn__arrow">↗</span></a>
      </div>`, undefined, filter === 'far' || filter === 'me' || filter === 'all' ? new Map([...times].filter(([, x]) => x >= FAR_OVER)) : undefined)
  } catch (e) {
    el.innerHTML = `<div class="empty"><h3>Can't reach Solana.</h3><p>${esc(explain(e))}</p><button class="btn btn--ghost" data-refresh>Try again</button></div>`
  }
}

$$<HTMLButtonElement>('[data-filter]').forEach((b) =>
  b.addEventListener('click', () => {
    filter = b.dataset.filter as typeof filter
    $$('[data-filter]').forEach((x) => x.classList.toggle('is-on', x === b))
    renderOffers()
  }),
)
document.addEventListener('click', (e) => {
  if ((e.target as Element).closest('[data-refresh]')) {
    if (view === 'mine') renderMine(true)
    else renderOffers(true)
  }
})

async function renderMine(force = false) {
  const el = $('[data-list="mine"]')
  const me = wallets.publicKey
  if (!me) {
    el.innerHTML = `<div class="empty"><h3>Who's this?</h3><p>Connect a wallet to see the offers you made.</p><button class="btn" data-connect>Connect wallet</button></div>`
    return
  }
  if (!offers || force) skeletons(el, 2)
  try {
    const all = await loadOffers(force)
    await paintCards(el, all.filter((o) => o.seller.equals(me)), `
      <div class="empty">
        <h3>No bags on the desk.</h3>
        <p>Make an offer and it shows up here. You can take it back whenever you like.</p>
        <a class="btn" href="./#sell">Make an offer <span class="btn__arrow">↗</span></a>
      </div>`, 'Manage')
  } catch (e) {
    el.innerHTML = `<div class="empty"><h3>Can't reach Solana.</h3><p>${esc(explain(e))}</p></div>`
  }
}
document.addEventListener('click', (e) => {
  if ((e.target as Element).closest('[data-connect]')) openWallets()
})

// ───────── market price (a guide only: offcurve never trades at it) ─────────
interface Market { price: boolean; sol?: number; usd?: number; solUsd?: number; liquidityUsd?: number | null; at?: number }
const markets = new Map<string, { at: number; m: Promise<Market | null> }>()
/** Jupiter's price for a token, through /api/price. Kept 15 s per token; null if it can't be had. */
function marketPrice(mint: string): Promise<Market | null> {
  const hit = markets.get(mint)
  if (hit && Date.now() - hit.at < 15_000) return hit.m
  const m = fetch(`/api/price?mint=${mint}`).then((r) => (r.ok ? r.json() : null)).catch(() => null) as Promise<Market | null>
  markets.set(mint, { at: Date.now(), m })
  return m
}
/** A plain decimal with `sig` significant digits, never e-notation: 0.0000000328, 1.25, 1,234. */
function plain(v: number, sig = 3): string {
  if (!(v > 0)) return '0'
  const d = Math.max(0, Math.min(18, sig - 1 - Math.floor(Math.log10(v))))
  return v.toFixed(d).replace(/(\.\d*?)0+$/, '$1').replace(/\.$/, '')
}
const usd = (v: number) =>
  v >= 1000 ? `$${Math.round(v).toLocaleString('en-US')}` : v >= 1 ? `$${v.toLocaleString('en-US', { maximumFractionDigits: 2 })}` : `$${plain(v, 2)}`
/** How a price per token compares with the market, in words. */
function versus(mine: number, mkt: number): { pct: number; text: string } {
  const pct = (mine / mkt - 1) * 100
  const r = Math.abs(pct) < 10 ? Math.round(Math.abs(pct) * 10) / 10 : Math.round(Math.abs(pct))
  if (Math.abs(pct) < 0.5) return { pct, text: 'about the market price' }
  return { pct, text: `${r.toLocaleString('en-US')}% ${pct < 0 ? 'below' : 'above'} market` }
}
const liqText = (l: number | null | undefined) =>
  l == null ? '' : l < 10_000 ? ` Thin pool, about ${usd(l)} deep: this price can be far off.` : ` Pool about ${usd(l)} deep.`

// ───────── sell ─────────
const form = $<HTMLFormElement>('[data-form="sell"]')
const sellState: { token: TokenInfo | null; have: bigint | null; exp: number; priv: boolean; held: Holding[]; mode: 'lot' | 'each'; market: Market | null; exact: { text: string; amount: bigint } | null} = {
  token: null, have: null, exp: 0, priv: false, held: [], mode: 'lot', market: null, exact: null,
}
const inp = (n: string) => form.elements.namedItem(n) as HTMLInputElement
let heldFor = ''

/** A clean Sell form: after an offer is made, and when the wallet changes (so B never sees A's token or balance). */
function resetSell() {
  form.reset()
  sellState.token = null
  sellState.have = null
  sellState.held = []
  heldFor = ''
  $('[data-sym]').textContent = 'tokens'
  $('[data-have]').textContent = ''
  $('[data-err]').textContent = ''
  $$('.is-bad', form).forEach((e) => e.classList.remove('is-bad'))
  setPriceMode('lot')
  markToken()
  paintTicket()
}

async function renderSell() {
  const me = wallets.publicKey
  const box = $('[data-tokens]')
  $('[data-testmint]').hidden = !me || !DEVNET
  conn.getMinimumBalanceForRentExemption(OFFER_LEN).then(async (a) => {
    const b = await conn.getMinimumBalanceForRentExemption(165)
    $('[data-rent]').textContent = sol(BigInt(a + b))
  }).catch(() => {})
  if (!me) {
    box.innerHTML = '<p class="muted">Connect a wallet to see your tokens. <button type="button" class="link" data-connect>Connect</button></p>'
    paintTicket()
    return
  }
  if (heldFor === me.toBase58()) {
    paintTicket()
    return
  }
  box.innerHTML = '<div class="skeleton" style="height:56px"></div><div class="skeleton" style="height:56px"></div>'
  try {
    const held = await holdings(me)
    if (wallets.publicKey?.toBase58() !== me.toBase58()) return // switched while it loaded
    heldFor = me.toBase58()
    sellState.held = held
    const infos = await Promise.all(held.slice(0, 12).map((h) => tokenInfo(h.mint).catch(() => null)))
    if (wallets.publicKey?.toBase58() !== me.toBase58()) return
    if (!held.length) {
      box.innerHTML = DEVNET ? '<p class="muted">No tokens in this wallet on devnet. Mint some test ones below.</p>' : '<p class="muted">No tokens in this wallet. Paste a mint address below, or connect the wallet that holds them.</p>'
    } else {
      box.innerHTML = held.slice(0, 12).map((h, i) => {
        const info = infos[i]
        const bad = info && !info.ok
        return `<button type="button" class="tok${bad ? ' is-bad' : ''}" data-mint="${h.mint.toBase58()}" ${bad ? 'title="Has a freeze authority, so the desk refuses it"' : ''}>
          <img class="tok__pic" src="${tokenPic(h.mint)}" data-pic="${h.mint.toBase58()}" alt="" />
          <span><span class="tok__sym">$${esc(info?.symbol ?? short(h.mint))}</span><span class="tok__amt">${fmtUnits(h.amount, h.decimals, 2)}${bad ? ' · frozen-able' : ''}</span></span>
        </button>`
      }).join('')
      $$<HTMLButtonElement>('.tok', box).forEach((b) => b.addEventListener('click', () => {
        if (b.classList.contains('is-bad')) {
          toast("This token has a freeze authority. Someone could freeze the vault, so the desk won't take it.", 'err', 5000)
          return
        }
        pickToken(new PublicKey(b.dataset.mint!))
      }))
      if (sellState.token) markToken()
    }
  } catch (e) {
    box.innerHTML = `<p class="muted">${esc(explain(e))}</p>`
  }
  paintTicket()
}

function markToken() {
  $$('.tok').forEach((b) => b.classList.toggle('is-on', b.dataset.mint === sellState.token?.mint.toBase58()))
}

/** `tries` > 1 for a mint made a moment ago, which the RPC may not show yet. */
async function pickToken(mint: PublicKey, tries = 1) {
  if (mint.toBase58() === WSOL) {
    $('[data-err]').textContent = "That's wrapped SOL. The desk sells tokens for SOL, so pick a token instead."
    return
  }
  let info: TokenInfo | null = null
  for (let i = 0; i < tries && !info; i++) {
    if (i) await new Promise((r) => setTimeout(r, 1500))
    info = await tokenInfo(mint).catch(() => null)
  }
  if (!info) {
    $('[data-err]').textContent = "That address isn't a token. Check you copied the mint address."
    return
  }
  if (!info.ok) {
    $('[data-err]').textContent = "This token has a freeze authority: someone could freeze it in the vault, so the desk won't take it."
    return
  }
  $('[data-err]').textContent = ''
  sellState.token = info
  const h = sellState.held.find((x) => x.mint.equals(mint))
  sellState.have = h ? h.amount : null
  $('[data-sym]').textContent = `$${info.symbol}`
  $('[data-have]').textContent = h ? `You have ${boxUnits(h.amount, info.decimals)}` : ''
  markToken()
  sellState.market = null
  paintTicket(true)
  loadMarket()
}

/** Fetch the picked token's market price and show it. Called on pick and every 20 s on the Sell tab. */
async function loadMarket() {
  const t = sellState.token
  if (!t) return
  const m = await marketPrice(t.mint.toBase58())
  if (sellState.token !== t) return // picked another token meanwhile
  sellState.market = m ?? { price: false }
  paintTicket()
}

function readSell() {
  const t = sellState.token
  // the box shows 2 decimals; a % chip's exact amount stands behind it until the box is edited
  const amount = !t ? null
    : sellState.exact && inp('amount').value.trim() === sellState.exact.text ? sellState.exact.amount
    : parseUnits(inp('amount').value, t.decimals)
  let price: bigint | null = null
  if (sellState.mode === 'lot') price = parseUnits(inp('price').value, 9)
  else {
    // per token: the lot costs ⌈per-token × amount⌉ lamports, rounded up for the seller
    const f = parseFrac(inp('price').value)
    if (f && t && amount) {
      const num = f[0] * 1_000_000_000n * amount
      const den = f[1] * 10n ** BigInt(t.decimals)
      price = (num + den - 1n) / den
    }
  }
  let taker: PublicKey | null = null
  let takerBad = false
  if (sellState.priv) {
    try { taker = new PublicKey(inp('taker').value.trim()) } catch { takerBad = true }
  }
  return { t, amount, price, taker, takerBad }
}

function paintTicket(flash = false) {
  const { t, amount, price } = readSell()
  const set = (k: string, v: string) => { $(`[data-p="${k}"]`).textContent = v }
  const amtText = t && amount ? fmtUnits(amount, t.decimals, 2) : '0'
  const el = $('[data-p="amount"]')
  el.classList.toggle('is-long', amtText.length > 11)
  // a scramble still running from an earlier pick would finish on the old number: stop it first
  gsap.killTweensOf(el)
  if (flash && !reduced) gsap.to(el, { duration: 0.5, scrambleText: { text: amtText, chars: '0123456789' } })
  else el.textContent = amtText
  const hint = (k: string, v: string) => { $(`[data-hint="${k}"]`).textContent = v }
  hint('amount', badComma(inp('amount').value) ? NUMBER_RULE : '')
  hint('price', badComma(inp('price').value) ? NUMBER_RULE : '')
  set('sym', t ? `$${t.symbol}` : '$TOKEN')
  set('price', price ? `${sol(price)} SOL for the lot` : '— SOL for the lot')
  set('each', t && amount && price && amount > 0n ? `${each(price, amount, t.decimals)} SOL a token` : '—')
  set('ends', sellState.exp ? new Date(Date.now() + sellState.exp * 1000).toLocaleString('en-GB', { dateStyle: 'medium', timeStyle: 'short' }) : 'never')
  set('who', sellState.priv ? (inp('taker').value.trim() ? short(inp('taker').value.trim()) : 'one wallet') : 'anyone')
  set('get', price ? `${sol(price)} SOL, all of it` : '—')
  paintMarket(t, amount, price)
  $('[data-each]').textContent = !(t && amount && price && amount > 0n) ? '—'
    : sellState.mode === 'lot' ? `= ${each(price, amount, t.decimals)} SOL a token`
    : `= ${sol(price)} SOL for all ${fmtUnits(amount, t.decimals, 4)}`
}

function paintMarket(t: TokenInfo | null, amount: bigint | null, price: bigint | null) {
  const box = $('[data-mkt]')
  const m = sellState.market
  box.hidden = !t || !m
  const setVs = (s: string) => { $('[data-p="vs"]').textContent = s }
  setVs('—')
  if (!t || !m) return
  const line = $('[data-mkt-line]')
  const vs = $('[data-mkt-vs]')
  const fine = $('[data-mkt-fine]')
  $('[data-mkt-chips]').hidden = !m.price
  if (!m.price || !m.sol) {
    line.textContent = 'No market price for this token: Jupiter has no pool for it yet.'
    vs.textContent = ''
    fine.textContent = 'Pick a price you are happy to sell at. Nobody can buy below it.'
    return
  }
  const tokens = amount && amount > 0n ? Number(amount) / 10 ** t.decimals : 0
  const sug = $('[data-mkt-sug]')
  if (tokens) {
    const worth = m.sol * tokens
    sug.innerHTML = `Suggested for ${boxUnits(amount!, t.decimals)} $${esc(t.symbol)}: <b>${plain(worth, 4)} SOL</b> (${usd(m.usd! * tokens)}), at the market price.`
  } else sug.textContent = 'Type how many to see a suggested price.'
  line.textContent = ''
  // the box's grey hint shows the suggestion in the box's own terms, until a price is typed
  inp('price').placeholder = tokens ? plain(sellState.mode === 'each' ? m.sol : m.sol * tokens, 4) : '0'

  const ago = Math.max(0, Math.round((Date.now() - (m.at ?? Date.now())) / 1000))
  fine.textContent = `From Jupiter, ${ago < 5 ? 'just now' : `${ago}s ago`}. A guide only: on offcurve your price is the price.${liqText(m.liquidityUsd)}`
  vs.textContent = ''
  if (price && tokens) {
    const v = versus(Number(price) / 1e9 / tokens, m.sol)
    setVs(v.text)
    vs.textContent = `Your price is ${v.text}.` +
      (v.pct < -30 ? ' Buyers will likely take it fast.' : v.pct > 50 ? ' Buyers may wait for the market to get there.' : '')
  }
}

/** A market chip: fill the price box with the market price ± pct, in the current price mode. */
function setFromMarket(pct: number) {
  const { t, amount } = readSell()
  const m = sellState.market
  if (!t || !m?.sol) return
  const perToken = m.sol * (1 + pct / 100)
  if (sellState.mode === 'each') inp('price').value = plain(perToken, 4)
  else {
    if (!amount || amount <= 0n) {
      $('[data-hint="price"]').textContent = 'Pick how many first, or switch to per token.'
      return inp('amount').focus()
    }
    inp('price').value = plain(perToken * (Number(amount) / 10 ** t.decimals), 4)
  }
  inp('price').classList.remove('is-bad')
  paintTicket()
}
$$<HTMLButtonElement>('[data-mkt-set]').forEach((b) => b.addEventListener('click', () => setFromMarket(Number(b.dataset.mktSet))))

function setPriceMode(m: 'lot' | 'each') {
  sellState.mode = m
  $$<HTMLButtonElement>('[data-mode]').forEach((b) => b.classList.toggle('is-on', b.dataset.mode === m))
  $('[data-priceunit]').textContent = m === 'lot' ? 'SOL' : 'SOL each'
}
$$<HTMLButtonElement>('[data-mode]').forEach((b) => b.addEventListener('click', () => {
  if (sellState.mode === b.dataset.mode) return
  inp('price').value = ''
  setPriceMode(b.dataset.mode as 'lot' | 'each')
  inp('price').focus()
  paintTicket()
}))

form.addEventListener('input', (e) => {
  const tgt = e.target as HTMLInputElement
  tgt.classList.remove('is-bad')
  $('[data-err]').textContent = ''
  if (tgt.name === 'mint') {
    const v = tgt.value.trim()
    if (v.length >= 32) {
      try { pickToken(new PublicKey(v)) } catch {
        tgt.classList.add('is-bad')
        $('[data-err]').textContent = "That isn't a mint address. It should look like 7xQ2…k9Fd, 32 to 44 letters and numbers."
      }
    } else if (v) {
      $('[data-err]').textContent = 'Keep pasting: a mint address is 32 to 44 characters.'
    }
  }
  paintTicket()
})

$$<HTMLButtonElement>('[data-pct]').forEach((b) => b.addEventListener('click', () => {
  const { t } = readSell()
  if (!t || sellState.have === null) {
    toast('Pick one of your tokens first.', 'err', 3000)
    return
  }
  const v = (sellState.have * BigInt(b.dataset.pct!)) / 100n
  const text = boxUnits(v, t.decimals)
  sellState.exact = { text, amount: v }
  inp('amount').value = text
  paintTicket(true)
}))

inp('amount').addEventListener('blur', () => {
  const t = sellState.token
  const el = inp('amount')
  if (!t || sellState.exact?.text === el.value.trim()) return
  const v = parseUnits(el.value, t.decimals)
  if (v === null || v === 0n) return
  el.value = boxUnits(v, t.decimals)
  sellState.exact = null
  paintTicket()
})

function chipGroup(sel: string, on: (b: HTMLButtonElement) => void) {
  const bs = $$<HTMLButtonElement>(`${sel} .chip`)
  bs.forEach((b) => b.addEventListener('click', () => {
    bs.forEach((x) => x.classList.toggle('is-on', x === b))
    on(b)
    paintTicket()
  }))
}
chipGroup('[data-expiry]', (b) => { sellState.exp = Number(b.dataset.exp) })
chipGroup('[data-who]', (b) => {
  sellState.priv = b.dataset.priv === '1'
  inp('taker').hidden = !sellState.priv
  if (sellState.priv) inp('taker').focus()
})

form.addEventListener('submit', async (e) => {
  e.preventDefault()
  const err = $('[data-err]')
  const { t, amount, price, taker, takerBad } = readSell()
  const bad = (name: string, msg: string) => {
    inp(name)?.classList.add('is-bad')
    err.textContent = msg
  }
  if (!wallets.publicKey) return openWallets()
  if (!t) return void (err.textContent = 'Pick a token first.')
  if (badComma(inp('amount').value)) return bad('amount', NUMBER_RULE)
  if (!amount || amount <= 0n) return bad('amount', `How many tokens? A number above zero, with at most ${t.decimals} decimals.`)
  if (sellState.have !== null && amount > sellState.have) return bad('amount', `You only have ${fmtUnits(sellState.have, t.decimals)}.`)
  if (amount >= 1n << 64n) return bad('amount', "That's more than the desk can count.")
  if (badComma(inp('price').value)) return bad('price', NUMBER_RULE)
  if (!price || price <= 0n) return bad('price', sellState.mode === 'each' && parseFrac(inp('price').value)
    ? 'That comes to less than one lamport for the lot. Raise the price.'
    : 'What do you want for it? A price above zero, at most 9 decimals.')
  if (price >= 1n << 64n) return bad('price', "That's more SOL than exists.")
  if (takerBad) return bad('taker', "That isn't a wallet address.")
  if (taker && taker.equals(wallets.publicKey)) return bad('taker', "That's you. Pick their wallet.")
  const btn = $<HTMLButtonElement>('[data-submit]')
  btn.disabled = true
  let offerKey: PublicKey | null = null
  const sig = await run('Locking', async () => {
    const { tx, offer } = await makeTx({
      seller: wallets.publicKey!, token: t, amount, price,
      expiry: sellState.exp ? Math.floor(Date.now() / 1000) + sellState.exp : null, taker,
    })
    offerKey = offer.publicKey
    // if the page reloads before this finishes, the next load checks whether the offer went through
    localStorage.setItem(PENDING, JSON.stringify({ key: offer.publicKey.toBase58(), at: Date.now() }))
    return { tx, extra: [offer] }
  })
  localStorage.removeItem(PENDING)
  btn.disabled = false
  if (sig && offerKey) {
    burst(btn)
    offers = null
    resetSell()
    history.pushState(null, '', `?o=${(offerKey as PublicKey).toBase58()}&new=1`)
    render()
    scrollTo({ top: 0 })
  }
})

$('[data-testmint]').addEventListener('click', async (e) => {
  const btn = e.currentTarget as HTMLButtonElement
  let mintKey: PublicKey | null = null
  const sig = await run('Minting test tokens', async () => {
    const { tx, mint } = await testTokenTx(wallets.publicKey!)
    mintKey = mint.publicKey
    return { tx, extra: [mint] }
  })
  if (sig && mintKey) {
    burst(btn)
    heldFor = ''
    await renderSell()
    pickToken(mintKey, 5)
  }
})

const PENDING = 'offcurve.pending'
/** An offer being locked when the page reloaded: tell the seller whether it went through, so they don't lock twice. */
async function checkPending() {
  let p: { key: string; at: number } | null = null
  try { p = JSON.parse(localStorage.getItem(PENDING) ?? 'null') } catch { /* nothing to check */ }
  if (!p) return
  if (Date.now() - p.at > 30 * 60_000) return localStorage.removeItem(PENDING)
  let o: Offer | null = null
  for (let i = 0; i < 4 && !o; i++) {
    if (i) await new Promise((r) => setTimeout(r, 2500))
    o = await fetchOffer(new PublicKey(p.key)).catch(() => null)
  }
  localStorage.removeItem(PENDING)
  if (o) toast(`Your offer from before the reload is live. <a href="?o=${p.key}">See it</a>. No need to lock it again.`, 'ok', 15000)
  else toast("The offer you were locking before the reload didn't go through. Your tokens are still in your wallet.", 'busy', 10000)
}

// ───────── one offer ─────────
/** A message to show once, at the top of the offer's side column, on its next paint. */
let flash: { key: string; html: string } | null = null

/** Each renderOffer call takes a number; a slower, older call that finishes later paints nothing. */
let offerGen = 0

async function renderOffer() {
  const gen = ++offerGen
  const stale = () => gen !== offerGen
  const box = $('[data-offer]')
  const q = new URLSearchParams(location.search)
  let key: PublicKey
  try { key = new PublicKey(q.get('o')!) } catch {
    box.innerHTML = `<div class="empty"><h3>That link is broken.</h3><p>The offer address in it isn't valid.</p><a class="btn" href="./#offers">See open offers</a></div>`
    return
  }
  const fresh = q.get('new') === '1'
  if (!flash) box.innerHTML = '<div class="skeleton" style="height:420px"></div><div class="skeleton" style="height:420px"></div>'
  let o: Offer | null = null
  try {
    // a brand-new offer may not be visible on every RPC node yet: ask a few times before calling it gone
    for (let i = 0; i < (fresh ? 6 : 1) && !o; i++) {
      if (i) await new Promise((r) => setTimeout(r, 1500))
      if (stale()) return
      o = await fetchOffer(key)
    }
  } catch (e) {
    if (stale()) return
    box.innerHTML = `<div class="empty"><h3>Can't reach Solana.</h3><p>${esc(explain(e))}</p></div>`
    return
  }
  if (stale()) return
  if (!o) {
    flash = null
    return paintGone(box, key, stale)
  }
  const [info, vault] = await Promise.all([tokenInfo(o.mint).catch(() => null), conn.getBalance(o.vault).catch(() => 0)])
  if (stale()) return
  paintOffer(box, o, info, fresh, vault)
}

const endsText = (o: Offer) => o.expiry === null ? 'never' : expired(o) ? 'ended'
  : `${new Date(o.expiry * 1000).toLocaleString('en-GB', { dateStyle: 'medium', timeStyle: 'short' })} · ${timeLeft(o.expiry)}`

/** The words for "Post on X". The link goes after them, and X draws the offer's own picture from it.
 *  A coin with no ticker gets its mint, never a made-up $cashtag. */
function postText(o: Offer, info: TokenInfo | null, mine: boolean) {
  const dec = o.decimals
  const left = o.amount - o.sold
  const tok = info?.named ? `$${info.symbol}` : `tokens (mint ${short(o.mint)})`
  const priceLine = `${each(o.price, o.amount, dec)} SOL each · ${sol(o.price, 6)} SOL for the lot`
  if (soldOut(o)) {
    return [`Sold out: all ${fmtUnits(o.amount, dec, 2)} ${tok} found buyers, off the curve.`, '', priceLine, 'Fixed price, no slippage, no chart.'].join('\n')
  }
  const head = mine
    ? `Selling ${fmtUnits(left, dec, 2)} ${tok} off the curve.`
    : `${fmtUnits(left, dec, 2)} ${tok} for sale, off the curve.`
  const lines = [head, '', priceLine, 'Buy all of it or a slice. Fixed price, no slippage, no chart.']
  if (o.expiry !== null && !expired(o)) lines.push(`${timeLeft(o.expiry).replace(/ left$/, "")} left to buy.`)
  if (o.taker) lines.push('Private: one wallet can buy it.')
  return lines.join('\n')
}

/** The offer page's "Vs market" row: this offer's price per token against Jupiter's. */
async function paintOfferMarket(o: Offer) {
  const m = await marketPrice(o.mint.toBase58())
  const row = document.querySelector<HTMLElement>('[data-offmkt]')
  if (!row || shown?.key !== o.key.toBase58()) return
  row.hidden = false
  const dd = row.querySelector('dd')!
  if (!m?.price || !m.sol) { dd.textContent = 'no market price'; return }
  const mine = Number(o.price) / 1e9 / (Number(o.amount) / 10 ** o.decimals)
  const v = versus(mine, m.sol)
  dd.textContent = `${v.text} (${plain(m.sol)} SOL)`
  dd.title = `Jupiter's price now.${liqText(m.liquidityUsd)}`
  // A buyer who doesn't look could pay many times the market: past 2× the market, say so loudly
  // and keep Buy off until they tick the box. The program takes any price the seller sets; this is the desk's own guard.
  const buy = document.querySelector<HTMLElement>('[data-buy]')
  const warn = buy?.querySelector<HTMLElement>('[data-warn]')
  if (!buy || !warn || !(mine > m.sol * OVER_MARKET)) return
  const x = mine / m.sol
  const much = x >= 10 ? `${Math.round(x).toLocaleString('en-US')}× the market price` : v.text
  warn.querySelector('[data-warn-text]')!.innerHTML =
    `<b>Check the price.</b> This offer asks ${plain(mine)} SOL per token: ${much}. ` +
    `Jupiter has it at ${plain(m.sol)} SOL right now, so you can likely buy it for less elsewhere.${liqText(m.liquidityUsd)}`
  warn.hidden = false
  buy.dispatchEvent(new Event('market'))
}
/** Past this many times the market price, the buyer must tick a box before Buy works. */
const OVER_MARKET = 2

/** What the open offer page shows, to notice when the chain has moved on. */
let shown: { key: string; sold: bigint; o: Offer } | null = null
let buying = false

function paintOffer(box: HTMLElement, o: Offer, info: TokenInfo | null, fresh: boolean, vaultRent: number) {
  shown = { key: o.key.toBase58(), sold: o.sold, o }
  const me = wallets.publicKey
  const dec = o.decimals
  const left = o.amount - o.sold
  const sym = info?.symbol ?? short(o.mint)
  const mine = !!(me && o.seller.equals(me))
  const url = offerUrl(o.key)
  const out = soldOut(o)
  const big = out ? 'Sold out' : fmtUnits(left, dec, 2)
  const said = postText(o, info, mine)
  const post = `https://x.com/intent/post?text=${encodeURIComponent(said)}&url=${encodeURIComponent(url)}`
  const forOther = !!(o.taker && !(me && o.taker.equals(me)))

  let side = ''
  if (mine && out) {
    side = `
      <div class="buy">
        <p class="mono label"><i></i>Your offer</p>
        <div class="done"><b>Sold out.</b><span>All ${fmtUnits(o.amount, dec, 2)} $${esc(sym)} found buyers. The SOL came to your wallet with each buy.</span></div>
        <dl class="sum mono">
          <div><dt>Rent waiting for you</dt><dd>${sol(BigInt(o.rent + vaultRent), 6)} SOL</dd></div>
        </dl>
        <button class="btn" data-cancel>Close it and collect the rent</button>
        <p class="fine mono">A sold-out offer stays open until you close it. Closing sends its rent back to you.</p>
      </div>`
  } else if (out) {
    side = `<div class="buy"><p class="mono label"><i></i>Buy</p><div class="note mono">Sold out. Every last token found a buyer.</div><a class="btn btn--ghost" href="./#offers">See what's still open <span class="btn__arrow">↗</span></a></div>`
  } else if (mine) {
    side = `
      <div class="buy">
        <p class="mono label"><i></i>Your offer</p>
        ${fresh ? '<div class="done"><b>It\'s live.</b><span>Now share the link. Anyone with it can buy.</span></div>' : ''}
        <dl class="sum mono">
          <div><dt>Still in the vault</dt><dd>${fmtUnits(left, dec)} $${esc(sym)}</dd></div>
          <div><dt>Sold so far</dt><dd>${fmtUnits(o.sold, dec)}</dd></div>
          <div><dt>Rent you get back</dt><dd>${sol(BigInt(o.rent + vaultRent), 6)} SOL</dd></div>
        </dl>
        <button class="btn btn--ghost" data-cancel>Cancel and take it all back</button>
        <p class="fine mono">Only you can cancel, and nothing can stop you. Tokens and rent come straight back.</p>
      </div>`
  } else if (expired(o)) {
    side = `<div class="buy"><p class="mono label"><i></i>Buy</p><div class="note mono">This offer has ended. Only the seller can take the tokens back now.</div></div>`
  } else if (forOther) {
    side = `<div class="buy"><p class="mono label"><i></i>Buy</p><div class="note mono">This is a private offer for ${short(o.taker!)}. ${me ? "That isn't your connected wallet." : 'Connect that wallet to buy.'}</div>${me ? '' : '<button class="btn" data-connect>Connect wallet</button>'}</div>`
  } else {
    side = `
      <div class="buy" data-buy>
        <p class="mono label"><i></i>Buy${o.taker ? ' · private, for you' : ''}</p>
        <div class="buy__qty">
          <div class="inrow">
            <input class="input input--big" data-qty inputmode="decimal" value="${boxUnits(left, dec)}" aria-label="How many" />
            <span class="unit mono">$${esc(sym)}</span>
          </div>
          <input class="range" type="range" min="1" max="1000" value="250" data-range aria-label="How much of what's left" />
          <div class="chips mono">
            <button class="chip" data-q="10">10%</button><button class="chip is-on" data-q="25">25%</button>
            <button class="chip" data-q="50">50%</button><button class="chip" data-q="100">All</button>
          </div>
          <p class="hint mono" data-qhint></p>
        </div>
        <div class="warn mono" data-warn hidden>
          <p data-warn-text></p>
          <label class="warn__ack"><input type="checkbox" data-ack /> <span>I know this is above the market price and I still want to buy.</span></label>
        </div>
        <dl class="sum mono">
          <div><dt>Price</dt><dd data-s="cost">—</dd></div>
          <div><dt>Desk fee, 0.5%</dt><dd data-s="fee">—</dd></div>
          <div data-ata hidden><dt>Your token account <span class="sum__note">(one time, it stays yours)</span></dt><dd data-s="ata">—</dd></div>
          <div><dt>Network fee, about</dt><dd>0.00002 SOL</dd></div>
          <div><dt>You get</dt><dd data-s="get">—</dd></div>
          <div class="sum__total"><dt>You pay, all in</dt><dd data-s="total">—</dd></div>
        </dl>
        <button class="btn btn--lg" data-take>${me ? 'Buy it' : 'Connect to buy'} <span class="btn__arrow">↗</span></button>
        <p class="fine mono">One transaction: your SOL goes to the seller and the tokens come to you, or nothing happens at all.</p>
      </div>`
  }

  box.innerHTML = `
    <div>
      <p class="mono label" style="margin-bottom:18px"><i></i>Offer ${short(o.key)} ${tags(o) ? `<span class="card__tags">${tags(o)}</span>` : ''}</p>
      <h1 class="offer__title"><b>${big}</b><br /><span>$${esc(sym)}</span></h1>
      ${fillBar(o)}
      <dl class="offer__meta mono" style="margin-top:22px">
        <div><dt>Each</dt><dd>${each(o.price, o.amount, dec)} SOL</dd></div>
        ${out ? '' : '<div data-offmkt hidden><dt>Vs market</dt><dd></dd></div>'}
        <div>${out ? `<dt>Went for</dt><dd>${sol(o.price)} SOL</dd>` : `<dt>All that's left</dt><dd>${sol(cost(left, o.price, o.amount))} SOL</dd>`}</div>
        <div><dt>Ends</dt><dd data-ends>${endsText(o)}</dd></div>
        <div><dt>Who can buy</dt><dd>${o.taker ? `only ${short(o.taker)}` : 'anyone'}</dd></div>
        <div><dt>Seller</dt><dd><a href="${explorer('address', o.seller.toBase58())}" target="_blank" rel="noopener">${short(o.seller)} ↗</a></dd></div>
        <div><dt>Token</dt><dd>${esc(info?.name ?? 'No name set')}</dd></div>
        <div><dt>Mint</dt><dd><a href="${explorer('address', o.mint.toBase58())}" target="_blank" rel="noopener" title="${o.mint.toBase58()}">${short(o.mint)} ↗</a></dd></div>
      </dl>
      <p class="fine mono">Anyone can make a coin called $${esc(sym)}. Check the mint address is the one you mean.</p>
      <p class="mono label" style="margin:30px 0 12px"><i></i>Share it</p>
      <div class="share">
        <span class="share__url mono">${esc(url)}</span>
        <button class="btn btn--mint btn--sm" data-copy>Copy link</button>
        <a class="btn btn--ghost btn--sm" href="${post}" target="_blank" rel="noopener">Post on X ↗</a>
      </div>
      <p class="mono label" style="margin:30px 0 12px"><i></i>History</p>
      <ol class="hist" data-hist><li class="hist__wait mono">Reading the chain…</li></ol>
    </div>
    ${side}`
  if (flash?.key === o.key.toBase58()) {
    const col = $('.buy', box)
    col?.insertAdjacentHTML('afterbegin', flash.html)
    flash = null
  }

  if (!out) paintOfferMarket(o)
  if (!reduced) {
    enter($$('.offer__title, .fill, .offer__meta, .share, .buy', box), 16, 0.06)
    gsap.from($('.offer__title b', box), { duration: 0.8, scrambleText: { text: big, chars: out ? 'SOLDUT' : '0123456789' } })
  }
  if (fresh && mine) setTimeout(() => burst($('.done', box)), 250)
  fillHistory(box, o.key, dec, out)

  $('[data-copy]', box).addEventListener('click', async (e) => {
    const b = e.currentTarget as HTMLButtonElement
    try { await navigator.clipboard.writeText(url) } catch { /* the link is on screen anyway */ }
    gsap.to(b, { duration: 0.4, scrambleText: { text: 'Copied ✓', chars: '01' } })
    setTimeout(() => gsap.to(b, { duration: 0.4, scrambleText: { text: 'Copy link', chars: '01' } }), 1600)
  })

  $('[data-cancel]', box)?.addEventListener('click', async (e) => {
    const btn = e.currentTarget as HTMLButtonElement
    btn.disabled = true
    const sig = await run('Cancelling', async () => ({ tx: cancelTx(wallets.publicKey!, o) }))
    btn.disabled = false
    if (sig) {
      burst(btn)
      offers = null
      heldFor = ''
      const what = out ? 'The rent came home.' : `${fmtUnits(left, dec)} $${esc(sym)} and the rent came home.`
      box.innerHTML = `<div class="empty"><h3>${out ? 'Closed.' : 'Back in your wallet.'}</h3><p>${what} <a href="${explorer('tx', sig)}" target="_blank" rel="noopener">See it ↗</a></p><a class="btn" href="./#sell">Make another <span class="btn__arrow">↗</span></a></div>`
    }
  })

  const buy = $('[data-buy]', box)
  if (!buy) return
  const qtyIn = $<HTMLInputElement>('[data-qty]', buy)
  const range = $<HTMLInputElement>('[data-range]', buy)
  const takeBtn = $<HTMLButtonElement>('[data-take]', buy)
  const NET_FEE = 20_000n // base fee plus a small priority fee; the wallet shows the exact one
  let ata = 0n // rent for the buyer's token account, if they don't have one for this coin yet
  let qty = (left * 25n) / 100n || left
  qtyIn.value = boxUnits(qty, dec)
  const warn = $('[data-warn]', buy)
  const ack = $<HTMLInputElement>('[data-ack]', buy)
  const gated = () => !warn.hidden && !ack.checked
  const paint = () => {
    const ok = qty > 0n && qty <= left
    const c = ok ? cost(qty, o.price, o.amount) : 0n
    const f = fee(c)
    const all = c + f + ata + NET_FEE
    const s = (k: string, v: string) => { $(`[data-s="${k}"]`, buy).textContent = v }
    s('cost', ok ? `${sol(c, 9)} SOL` : '—')
    s('fee', ok ? `${sol(f, 9)} SOL` : '—')
    s('ata', `${sol(ata, 9)} SOL`)
    $('[data-ata]', buy).hidden = ata === 0n
    s('get', ok ? `${fmtUnits(qty, dec)} $${sym}` : '—')
    s('total', ok ? `${sol(all, 9)} SOL` : '—')
    const held = gated()
    takeBtn.disabled = (!ok || held) && !!me
    if (me) {
      takeBtn.innerHTML = ok && held ? 'Tick the box above to buy'
        : ok ? `Buy for ${sol(all, 6)} SOL <span class="btn__arrow">↗</span>`
        : qty > left ? `Only ${fmtUnits(left, dec, 2)} left` : 'Type how many to buy'
    }
    const raw = qtyIn.value
    $('[data-qhint]', buy).textContent = badComma(raw) ? NUMBER_RULE : qty > left ? `Only ${fmtUnits(left, dec)} left.` : ''
  }
  if (me) {
    const mineAta = getAssociatedTokenAddressSync(o.mint, me, false, o.tokProg)
    Promise.all([conn.getAccountInfo(mineAta), conn.getMinimumBalanceForRentExemption(165)]).then(([a, r]) => {
      ata = a ? 0n : BigInt(r)
      if (buy.isConnected) paint()
    }).catch(() => {})
  }
  buy.addEventListener('market', () => paint())
  ack.addEventListener('change', () => paint())
  const setChip = (pct: number | null) => $$('[data-q]', buy).forEach((b) => b.classList.toggle('is-on', Number(b.dataset.q) === pct))
  qtyIn.addEventListener('input', () => {
    const v = parseUnits(qtyIn.value, dec)
    qtyIn.classList.toggle('is-bad', v === null || v > left || v === 0n)
    qty = v ?? 0n
    if (v && v <= left) range.value = String(Math.max(1, Math.round((Number(v) / Number(left)) * 1000)))
    setChip(null)
    paint()
  })
  range.addEventListener('input', () => {
    const r = BigInt(range.value)
    qty = r >= 1000n ? left : (left * r) / 1000n || 1n
    qtyIn.value = boxUnits(qty, dec)
    qtyIn.classList.remove('is-bad')
    setChip(r >= 1000n ? 100 : null)
    paint()
  })
  $$<HTMLButtonElement>('[data-q]', buy).forEach((b) => b.addEventListener('click', () => {
    const p = BigInt(b.dataset.q!)
    qty = p === 100n ? left : (left * p) / 100n || 1n
    qtyIn.value = boxUnits(qty, dec)
    range.value = String(Number(p) * 10)
    qtyIn.classList.remove('is-bad')
    setChip(Number(p))
    paint()
  }))
  takeBtn.addEventListener('click', async () => {
    if (!wallets.publicKey) return openWallets()
    if (gated()) return
    takeBtn.disabled = true
    buying = true
    // read the offer again first: a tab left open may be showing what was left minutes ago
    const now = await fetchOffer(o.key).catch(() => o)
    if (!now || now.sold !== o.sold) {
      buying = false
      flash = now ? { key: o.key.toBase58(), html: '<div class="note mono">Someone bought some while you were looking. These are the numbers now.</div>' } : null
      toast(now ? 'The offer changed while you were looking. Check the new numbers.' : 'This offer just closed: it sold out or the seller took it back.', 'err', 6000)
      renderOffer()
      return
    }
    const got = qty
    const sig = await run('Buying', async () => ({ tx: takeTx(wallets.publicKey!, o, got).tx }))
    buying = false
    takeBtn.disabled = false
    if (sig) {
      burst(takeBtn)
      offers = null
      heldFor = ''
      flash = {
        key: o.key.toBase58(),
        html: `<div class="done"><b>Yours.</b><span class="mono">${fmtUnits(got, dec)} $${esc(sym)} are in your wallet. <a href="${explorer('tx', sig)}" target="_blank" rel="noopener">See it ↗</a></span></div>`,
      }
      renderOffer()
    }
  })
  paint()
}

// ───────── history: what happened to one offer ─────────
function histRow(e: Ev, dec: number): string {
  const me = wallets.publicKey?.toBase58()
  const who = (k: string) => (k === me ? 'You' : short(k))
  const n = (s: string) => `<b>${fmtUnits(BigInt(s), dec, 2)}</b>`
  const text =
    e.kind === 'make' ? `${who(e.seller)} posted ${n(e.amount!)} for ${sol(BigInt(e.price!))} SOL`
    : e.kind === 'take' ? `${who(e.buyer!)} bought ${n(e.qty!)} for ${sol(BigInt(e.paid!), 6)} SOL`
    : e.qty === '0' ? `${who(e.seller)} closed it. The rent went home.`
    : `${who(e.seller)} took back ${n(e.qty!)}`
  const when = new Date(e.time * 1000).toLocaleString('en-GB', { dateStyle: 'medium', timeStyle: 'short' })
  const link = `<a class="hist__tx mono" href="${explorer('tx', e.sig)}" target="_blank" rel="noopener" aria-label="See the transaction">↗</a>`
  const row = `<li class="hist__${e.kind}"><span class="hist__t mono" title="${when}">${ago(e.time)}</span><span class="hist__x">${text}</span>${link}</li>`
  return e.soldOut ? row + '<li class="hist__out"><span class="hist__t mono"></span><span class="hist__x"><b>Sold out.</b> Every last token found a buyer.</span><span></span></li>' : row
}

const NO_HISTORY = 'The RPC is rationing history reads right now. Give it a minute.'

/** One offer's history, oldest first. A busy RPC turns requests away for a few seconds, so try again
 *  twice, a little later each time, before giving up. */
async function offerEvents(key: PublicKey, outNow: boolean, tries = 3): Promise<Ev[]> {
  const k = key.toBase58()
  for (let i = 1; ; i++) {
    try {
      const evs = (await eventsFor(key, 60)).filter((e) => e.offer === k)
      return chrono(markSoldOut(evs, outNow ? new Set([k]) : undefined))
    } catch (e) {
      if (i >= tries) throw e
      await new Promise((r) => setTimeout(r, 2000 * i))
    }
  }
}

async function fillHistory(box: HTMLElement, key: PublicKey, dec: number, outNow: boolean) {
  const el = $('[data-hist]', box)
  try {
    const evs = await offerEvents(key, outNow)
    if (!el.isConnected) return
    el.innerHTML = evs.length ? evs.map((e) => histRow(e, dec)).join('') : '<li class="hist__wait mono">Nothing yet.</li>'
    if (!reduced) enter($$('li', el), 8, 0.04)
  } catch (e) {
    if (!el.isConnected) return
    el.innerHTML = `<li class="hist__wait mono">${e instanceof NoHistory ? NO_HISTORY : "Couldn't read the history just now."} <button class="link" data-again>Try again</button></li>`
    $('[data-again]', el).addEventListener('click', () => {
      el.innerHTML = '<li class="hist__wait mono">Reading the chain…</li>'
      fillHistory(box, key, dec, outNow)
    })
  }
}

/** A closed offer: say how it ended, from its history. */
async function paintGone(box: HTMLElement, key: PublicKey, stale: () => boolean) {
  let evs: Ev[] = []
  try { evs = await offerEvents(key, false) } catch { /* the plain message below */ }
  if (stale()) return
  if (!evs.length) {
    box.innerHTML = `<div class="empty"><h3>This one's gone.</h3><p>Sold out, or the seller took it back. Either way, it's closed.</p><a class="btn" href="./#offers">See open offers <span class="btn__arrow">↗</span></a></div>`
    return
  }
  const info = await tokenInfo(new PublicKey(evs[0].mint)).catch(() => null)
  if (stale()) return
  const dec = info?.decimals ?? 0
  const sym = esc(info?.symbol ?? short(evs[0].mint))
  const make = evs.find((e) => e.kind === 'make')
  const out = evs.some((e) => e.soldOut)
  box.innerHTML = `
    <div class="empty">
      <h3>${out ? 'Sold out.' : 'Taken back.'}</h3>
      <p>${out ? `All ${make ? `${fmtUnits(BigInt(make.amount!), dec, 2)} ` : ''}$${sym} found buyers. The offer is closed now.` : `The seller took the rest of the $${sym} back. This offer is closed.`}</p>
      <a class="btn" href="./#offers">See open offers <span class="btn__arrow">↗</span></a>
    </div>
    <div>
      <p class="mono label" style="margin-bottom:12px"><i></i>History</p>
      <ol class="hist">${evs.map((e) => histRow(e, dec)).join('')}</ol>
    </div>`
  if (!reduced) enter($$('.empty, .hist li', box), 12, 0.04)
}

// ───────── alerts: sales on your bags ─────────
// Read from your wallet's own transactions, so there is nothing to sign up for. A tab that is open
// checks every 20 seconds and pings on a new sale.
const seenKey = (me: string) => `offcurve.seen.${me}`
const isSale = (e: Ev, me: string) => e.kind === 'take' && e.seller === me && e.buyer !== me
let alertEvs: Ev[] = []
let alertsFor = ''
let heard: Set<string> | null = null // sales this tab already knows about
let watchingSince = Math.floor(Date.now() / 1000) - 5 // sales after this are news
let pollPause = 0 // the RPC said "too many": skip polls until then

async function loadAlerts(): Promise<Ev[]> {
  const me = wallets.publicKey
  if (!me) return []
  const k = me.toBase58()
  const [evs, all] = await Promise.all([eventsFor(me, 30), loadOffers().catch(() => [] as Offer[])])
  if (wallets.publicKey?.toBase58() !== k) return alertsFor === k ? alertEvs : [] // switched while it loaded
  const outNow = new Set(all.filter(soldOut).map((o) => o.key.toBase58()))
  alertEvs = markSoldOut(evs.filter((e) => e.seller === k || e.buyer === k), outNow)
  alertsFor = k
  return alertEvs
}

async function alertRow(e: Ev, me: string, seen: number, openOut: Set<string>): Promise<string> {
  const mint = new PublicKey(e.mint)
  const info = await tokenInfo(mint).catch(() => null)
  const dec = info?.decimals ?? 0
  const sym = `$${esc(info?.symbol ?? short(mint))}`
  const n = (s: string) => fmtUnits(BigInt(s), dec, 2)
  const sale = isSale(e, me)
  const [head, sub] =
    sale ? [`Sold ${n(e.qty!)} ${sym}`, `${short(e.buyer!)} paid you ${sol(BigInt(e.paid!), 6)} SOL`]
    : e.kind === 'take' ? [`You bought ${n(e.qty!)} ${sym}`, `${sol(BigInt(e.paid!) + BigInt(e.fee!), 6)} SOL with the fee`]
    : e.kind === 'make' ? [`You posted ${n(e.amount!)} ${sym}`, `${sol(BigInt(e.price!))} SOL for the lot`]
    : e.qty === '0' ? [`You closed ${sym}`, 'The rent came home.']
    : [`You took back ${n(e.qty!)} ${sym}`, 'Tokens and rent came home.']
  const out = sale && e.soldOut
    ? `<span class="alert__out mono">Sold out${openOut.has(e.offer) ? ' · close it to collect the rent →' : ''}</span>`
    : ''
  return `
    <div class="alert${sale ? ' alert--sale' : ''}${sale && e.time > seen ? ' is-new' : ''}">
      <img class="tok__pic" src="${tokenPic(mint)}" data-pic="${mint.toBase58()}" alt="" />
      <a class="alert__body" href="?o=${e.offer}"><b>${head}</b><span class="mono">${sub}</span>${out}</a>
      <span class="alert__t mono">${ago(e.time)}</span>
      <a class="alert__tx mono" href="${explorer('tx', e.sig)}" target="_blank" rel="noopener" aria-label="See the transaction">↗</a>
    </div>`
}

async function renderAlerts() {
  const el = $('[data-list="alerts"]')
  const me = wallets.publicKey
  paintPing()
  if (!me) {
    el.innerHTML = `<div class="empty"><h3>Who's this?</h3><p>Connect a wallet to see the sales on your bags.</p><button class="btn" data-connect>Connect wallet</button></div>`
    return
  }
  const k = me.toBase58()
  if (alertsFor !== k) el.innerHTML = '<div class="skeleton" style="height:76px"></div>'.repeat(3)
  try {
    const evs = await loadAlerts()
    if (view !== 'alerts' || wallets.publicKey?.toBase58() !== k) return
    const seen = Number(localStorage.getItem(seenKey(k)) ?? 0)
    const openOut = new Set((offers ?? []).filter(soldOut).map((o) => o.key.toBase58()))
    el.innerHTML = evs.length
      ? (await Promise.all(evs.map((e) => alertRow(e, k, seen, openOut)))).join('')
      : `<div class="empty"><h3>All quiet.</h3><p>When someone buys from one of your bags, it lands here. Keep a tab open and you get a ping too.</p><a class="btn" href="./#sell">Make an offer <span class="btn__arrow">↗</span></a></div>`
    if (!reduced) enter($$('.alert', el), 12, 0.04)
    localStorage.setItem(seenKey(k), String(Math.floor(Date.now() / 1000)))
    paintBadge()
  } catch (e) {
    el.innerHTML = e instanceof NoHistory
      ? `<div class="empty"><h3>Busy. Try again in a minute.</h3><p>Alerts read your wallet's transactions, and the RPC is turning reads away for a moment.</p><button class="btn btn--ghost" data-alerts-again>Try again</button></div>`
      : `<div class="empty"><h3>Can't reach Solana.</h3><p>${esc(explain(e))}</p></div>`
  }
}

function paintBadge() {
  const b = $('[data-badge]')
  const me = wallets.publicKey?.toBase58()
  const seen = me ? Number(localStorage.getItem(seenKey(me)) ?? 0) : 0
  const n = me && alertsFor === me ? alertEvs.filter((e) => isSale(e, me) && e.time > seen).length : 0
  const was = b.hidden ? 0 : Number(b.dataset.n ?? 0)
  b.hidden = n === 0
  b.dataset.n = String(n)
  b.textContent = n > 9 ? '9+' : String(n)
  if (n > was && !reduced) gsap.fromTo(b, { scale: 1.8 }, { scale: 1, duration: 0.5, ease: 'back.out(3)' })
}

async function announce(e: Ev) {
  const info = await tokenInfo(new PublicKey(e.mint)).catch(() => null)
  const n = fmtUnits(BigInt(e.qty!), info?.decimals ?? 0, 2)
  const sym = `$${info?.symbol ?? short(e.mint)}`
  const got = sol(BigInt(e.paid!), 6)
  toast(`<b>Sold ${n} ${esc(sym)}</b> · +${got} SOL${e.soldOut ? ' · sold out' : ''} <a href="?o=${e.offer}">See it</a>`, 'ok', 9000)
  if ('Notification' in window && Notification.permission === 'granted') {
    const note = new Notification(e.soldOut ? `Sold out: ${sym}` : `Someone bought your ${sym}`, { body: `${n} ${sym} for ${got} SOL`, tag: e.sig })
    note.onclick = () => {
      window.focus()
      history.pushState(null, '', `${location.pathname}?o=${e.offer}`)
      render()
      note.close()
    }
  }
}

async function poll() {
  const me = wallets.publicKey
  if (!me) {
    heard = null
    paintBadge()
    return
  }
  const k = me.toBase58()
  if (Date.now() < pollPause) return
  try {
    const sales = (await loadAlerts()).filter((e) => isSale(e, k))
    if (wallets.publicKey?.toBase58() !== k) return
    // new = not announced yet, and made after this tab started watching (older ones are just history)
    const known = heard ?? new Set<string>()
    const fresh = sales.filter((e) => !known.has(e.sig) && e.time >= watchingSince)
    for (const e of chrono(fresh)) announce(e)
    if (fresh.length) {
      offers = null
      const here = new URLSearchParams(location.search).get('o')
      if (view === 'alerts') renderAlerts()
      else if (view === 'mine' || view === 'offers') render()
      else if (view === 'offer' && fresh.some((e) => e.offer === here)) renderOffer()
    }
    heard = new Set([...known, ...sales.map((e) => e.sig)])
    paintBadge()
  } catch (e) {
    if (e instanceof NoHistory) pollPause = Date.now() + 120_000 // otherwise the next round tries again
  }
}

const pingBtn = $<HTMLButtonElement>('[data-ping]')
function paintPing() {
  const can = 'Notification' in window
  const p = can ? Notification.permission : 'denied'
  pingBtn.textContent = p === 'granted' ? 'Pings on ✓' : 'Ping me on a sale'
  pingBtn.classList.toggle('is-on', p === 'granted')
  $('[data-ping-note]').textContent = !can
    ? "This browser can't do pings."
    : p === 'granted' ? 'They come while a desk tab is open.' : p === 'denied' ? 'Pings are blocked in your browser settings.' : ''
}
document.addEventListener('click', (e) => {
  if ((e.target as Element).closest('[data-alerts-again]')) renderAlerts()
})
pingBtn.addEventListener('click', async () => {
  if (!('Notification' in window) || Notification.permission === 'granted') return
  await Notification.requestPermission()
  paintPing()
})

// ───────── fee box ─────────
/** Only the fee wallet itself sees the fee box and its sweep button. */
async function paintFeeBox() {
  const mine = !!wallets.publicKey?.equals(FEE_WALLET)
  $('[data-feeline]').hidden = !mine
  if (!mine) return
  try {
    const s = await sweepable()
    $('[data-feebox]').textContent = `${sol(BigInt(s.out), 6)} SOL`
  } catch { /* fine */ }
}
$('[data-sweep]').addEventListener('click', async () => {
  const s = await sweepable().catch(() => null)
  if (!s || s.out <= 0) {
    toast('Nothing to sweep yet. The fee box only keeps its rent.', 'ok', 3500)
    return
  }
  const sig = await run('Sweeping fees', async () => ({ tx: sweepTx(BigInt(s.out)) }))
  if (sig) paintFeeBox()
})

// ───────── start ─────────
$<HTMLAnchorElement>('[data-home]').href = LANDING_URL
paintWallet()
render()
paintFeeBox()
poll()
setInterval(() => {
  if (document.hidden) return
  poll()
  refreshBalance()
  checkShown()
  if (view === 'sell') loadMarket()
}, 20_000)
setInterval(() => {
  // keep "time left" honest
  if (document.hidden) return
  if (view === 'offers' && $$('.tag--blue').length) renderOffers()
  if (view === 'offer' && shown) {
    const el = $('[data-ends]')
    if (el) el.textContent = endsText(shown.o)
  }
}, 30_000)
// back to a tab left open: show what is true now, not what was true when it was last looked at
document.addEventListener('visibilitychange', () => {
  if (document.hidden) return
  refreshBalance()
  offers = null
  if (view === 'offer') checkShown()
  else render()
})
checkPending()

/** The open offer page: if the chain moved on (a sale, a close), paint it again. */
async function checkShown() {
  if (view !== 'offer' || !shown || buying) return
  const was = shown
  const now = await fetchOffer(new PublicKey(was.key)).catch(() => undefined)
  if (now === undefined || shown !== was || buying) return
  if (!now || now.sold !== was.sold) {
    if (now) flash = { key: was.key, html: '<div class="note mono">Someone just bought some. These are the numbers now.</div>' }
    renderOffer()
  }
}

launchBar()
