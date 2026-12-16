import './landing.css'
import gsap from 'gsap'
import { ScrollTrigger } from 'gsap/ScrollTrigger'
import { SplitText } from 'gsap/SplitText'
import { ScrambleTextPlugin } from 'gsap/ScrambleTextPlugin'
import { Scene, type SceneState } from './gl/scene'
import { APP_URL, PROGRAM_ID, REPO_URL, RPC_URL } from '../shared/config'
import { launchBar } from '../shared/launch'
import { initExits } from './exits'
import { initProof } from './proof'

gsap.registerPlugin(ScrollTrigger, SplitText, ScrambleTextPlugin)

const $ = <T extends Element = HTMLElement>(s: string, r: ParentNode = document) => r.querySelector(s) as T
const $$ = <T extends Element = HTMLElement>(s: string, r: ParentNode = document) => Array.from(r.querySelectorAll(s)) as T[]
const reduce = matchMedia('(prefers-reduced-motion: reduce)').matches
const mobile = () => window.innerWidth < 900
const SCRAMBLE = '█▓▒░<>/\\01x+'

/**
 * Scrambles `el` into `text` without moving anything around it. The scramble glyphs come
 * from a fallback font with other widths, and a reveal starts from no text at all, so the
 * box would jump: an invisible copy of the final text holds the size, the scramble plays on top.
 */
function scramble(el: HTMLElement, text: string, vars: gsap.TweenVars = {}, scr: object = {}, from?: string) {
  let live = el.querySelector<HTMLElement>(':scope > .hold > .hold__live')
  let ghost = el.querySelector<HTMLElement>(':scope > .hold > .hold__ghost')
  if (!live || !ghost) {
    const box = document.createElement('span')
    box.className = 'hold'
    ghost = document.createElement('span')
    ghost.className = 'hold__ghost'
    ghost.setAttribute('aria-hidden', 'true')
    live = document.createElement('span')
    live.className = 'hold__live'
    live.textContent = el.textContent ?? ''
    box.append(ghost, live)
    el.replaceChildren(box)
  }
  ghost.textContent = text
  if (from !== undefined) live.textContent = from
  return gsap.to(live, { duration: 0.5, ...vars, scrambleText: { text, chars: SCRAMBLE, ...scr } })
}

// ───────── links ─────────
$$<HTMLAnchorElement>('[data-app-link]').forEach((a) => (a.href = APP_URL))
const appHost = new URL(APP_URL, location.href).host
$('[data-link-demo]').textContent = `${appHost}/?o=7xQ2…k9Fd`
if (REPO_URL) {
  const r = $<HTMLAnchorElement>('[data-repo-link]')
  r.href = REPO_URL
  r.hidden = false
}

// ───────── WebGL ─────────
let scene: Scene | null = null
try {
  scene = new Scene($<HTMLCanvasElement>('#gl'))
} catch (e) {
  document.body.classList.add('no-gl')
  console.warn('WebGL unavailable', e)
}
const state: SceneState = scene?.state ?? ({} as SceneState)
if (import.meta.env.DEV) (window as unknown as { __scene: unknown }).__scene = scene

// Dev only: ?shot=<0..1> skips the loader and jumps to that point of the page, for screenshots.
const shotParams = import.meta.env.DEV ? new URLSearchParams(location.search) : null
const SHOT = shotParams?.has('shot') ? Number(shotParams.get('shot')) : null

// ───────── loader ─────────
async function boot() {
  const loader = $('.loader')
  if (SHOT !== null) {
    gsap.ticker.lagSmoothing(0)
    loader.remove()
    document.body.classList.remove('is-loading')
    intro()
    await document.fonts.ready
    setTimeout(() => {
      ScrollTrigger.refresh()
      buildMaster()
      window.scrollTo(0, SHOT * ScrollTrigger.maxScroll(window))
      const mx = Number(shotParams!.get('mx') ?? -1), my = Number(shotParams!.get('my') ?? -1)
      if (mx >= 0) window.dispatchEvent(new PointerEvent('pointermove', { clientX: mx, clientY: my, pointerType: 'mouse' }))
    }, 300)
    return
  }
  const bar = $('.loader__bar')
  const cells = Array.from({ length: 24 }, () => bar.appendChild(document.createElement('i')))
  const count = $('.loader__count')
  await Promise.race([document.fonts.ready, new Promise((r) => setTimeout(r, 4000))])
  const o = { n: 0 }
  const tl = gsap.timeline()
  tl.to(o, {
    n: 486,
    duration: reduce ? 0.2 : 1.15,
    ease: 'power2.inOut',
    onUpdate: () => {
      count.textContent = String(Math.round(o.n)).padStart(3, '0')
      const lit = Math.round((o.n / 486) * cells.length)
      cells.forEach((c, i) => c.classList.toggle('on', i < lit))
    },
  })
  tl.set('.loader__done', { opacity: 1 })
  tl.to({}, { duration: reduce ? 0 : 0.35 })
  await tl
  await pixelOut(loader)
  loader.remove()
  document.body.classList.remove('is-loading')
  intro()
}

/** The loader breaks up into blocks that blink blue and vanish. */
function pixelOut(el: HTMLElement): Promise<void> {
  return new Promise((done) => {
    const c = document.createElement('canvas')
    const S = window.innerWidth < 700 ? 28 : 40
    c.width = window.innerWidth
    c.height = window.innerHeight
    el.append(c)
    $('.loader__box', el).style.visibility = 'hidden'
    el.style.background = 'transparent'
    const g = c.getContext('2d')!
    const cols = Math.ceil(c.width / S), rows = Math.ceil(c.height / S)
    const order = Array.from({ length: cols * rows }, (_, i) => i).sort(() => Math.random() - 0.5)
    g.fillStyle = '#edebe5'
    g.fillRect(0, 0, c.width, c.height)
    const p = { v: 0 }
    gsap.to(p, {
      v: 1,
      duration: reduce ? 0.01 : 0.85,
      ease: 'power1.in',
      onUpdate: () => {
        const n = Math.floor(p.v * order.length)
        const blue = Math.floor(Math.min(1, p.v + 0.12) * order.length)
        for (let k = 0; k < blue; k++) {
          const i = order[k]
          const x = (i % cols) * S, y = Math.floor(i / cols) * S
          if (k < n) g.clearRect(x, y, S, S)
          else {
            g.fillStyle = k % 9 === 0 ? '#19f5a6' : '#2a22ff'
            g.fillRect(x, y, S, S)
          }
        }
      },
      onComplete: () => done(),
    })
  })
}

// ───────── split text ─────────
const splits = new Map<HTMLElement, SplitText>()
function split(el: HTMLElement): SplitText {
  let s = splits.get(el)
  if (!s) {
    s = SplitText.create(el, { type: 'words,chars', wordsClass: 'word', charsClass: 'char', aria: 'auto' })
    splits.set(el, s)
  }
  return s
}
$$('[data-split]').forEach((el) => {
  const s = split(el)
  gsap.set(s.chars, { yPercent: 110, opacity: 0 })
  el.style.overflow = 'hidden'
  el.style.paddingBottom = '0.06em'
})

function intro() {
  if (scene) {
    gsap.fromTo(state, { intro: 0 }, { intro: 1, duration: reduce ? 0.01 : 2.4, ease: 'power3.out' })
  }
  const lines = $$('.hero [data-split]')
  lines.forEach((el, i) => {
    gsap.to(split(el).chars, { yPercent: 0, opacity: 1, duration: 1, ease: 'expo.out', stagger: 0.035, delay: 0.15 + i * 0.18 })
  })
  $$('.hero [data-reveal]').forEach((el, i) => reveal(el, 0.55 + i * 0.12))
  gsap.from('.nav > *', { y: -24, opacity: 0, duration: 0.8, ease: 'expo.out', stagger: 0.06 })
  gsap.from('.hud > div, .mint', { opacity: 0, duration: 0.5, ease: 'steps(5)', stagger: 0.08, delay: 0.6 })
  gsap.from('.hero__poke', { opacity: 0, x: -10, delay: 1.8, duration: 0.6, ease: 'steps(6)' })
  setupScroll()
}

// ───────── reveals ─────────
function reveal(el: HTMLElement, delay = 0) {
  const kind = el.dataset.reveal
  if (kind === 'label') {
    scramble(el, el.textContent ?? '', { duration: 1, delay }, { speed: 0.6, revealDelay: 0.1 }, '')
  } else if (kind === 'card') {
    pixelIn(el, delay)
  } else {
    gsap.fromTo(el, { opacity: 0, y: 26 }, { opacity: 1, y: 0, duration: 0.9, delay, ease: 'expo.out' })
    // clear the clip once it's open, or it keeps cutting off anything that moves past the edge (the magnet button)
    gsap.fromTo(el, { clipPath: 'inset(0 0 100% 0)' }, { clipPath: 'inset(0 0 0% 0)', duration: 0.6, delay, ease: 'steps(6)', clearProps: 'clipPath' })
  }
}

/** Covers an element in blocks, then knocks them out in random order. */
function pixelIn(el: HTMLElement, delay = 0) {
  const r = el.getBoundingClientRect()
  const c = document.createElement('canvas')
  const S = 18
  c.width = Math.ceil(r.width / S)
  c.height = Math.ceil(r.height / S)
  Object.assign(c.style, {
    position: 'absolute', inset: '0', width: '100%', height: '100%', zIndex: '5',
    imageRendering: 'pixelated', pointerEvents: 'none',
  })
  if (getComputedStyle(el).position === 'static') el.style.position = 'relative'
  el.append(c)
  const g = c.getContext('2d')!
  g.fillStyle = '#2a22ff'
  g.fillRect(0, 0, c.width, c.height)
  const order = Array.from({ length: c.width * c.height }, (_, i) => i).sort(() => Math.random() - 0.5)
  const p = { v: 0 }
  gsap.to(p, {
    v: 1, duration: 0.7, delay, ease: 'power2.in',
    onUpdate: () => {
      const n = Math.floor(p.v * order.length)
      for (let k = 0; k < n; k++) g.clearRect(order[k] % c.width, Math.floor(order[k] / c.width), 1, 1)
    },
    onComplete: () => c.remove(),
  })
}

function setupReveals() {
  $$('[data-reveal]').forEach((el) => {
    if (el.closest('.hero')) return
    if (el.dataset.reveal !== 'label') gsap.set(el, { opacity: el.dataset.reveal === 'card' ? 1 : 0 })
    ScrollTrigger.create({ trigger: el, start: 'top 88%', once: true, onEnter: () => reveal(el) })
  })
  $$('[data-split]').forEach((el) => {
    if (el.closest('.hero') || el.closest('.step')) return
    ScrollTrigger.create({
      trigger: el, start: 'top 85%', once: true,
      onEnter: () => gsap.to(split(el).chars, { yPercent: 0, opacity: 1, duration: 0.9, ease: 'expo.out', stagger: 0.018 }),
    })
  })
}

// ───────── cursor ─────────
function setupCursor() {
  if (matchMedia('(hover: none)').matches) return
  const cur = $('.cursor')
  const dot = $('.cursor__dot', cur), ring = $('.cursor__ring', cur), label = $('.cursor__label', cur)
  const dx = gsap.quickTo(dot, 'x', { duration: 0.08, ease: 'power3' })
  const dy = gsap.quickTo(dot, 'y', { duration: 0.08, ease: 'power3' })
  const rx = gsap.quickTo(ring, 'x', { duration: 0.32, ease: 'power3' })
  const ry = gsap.quickTo(ring, 'y', { duration: 0.32, ease: 'power3' })
  const names: Record<string, string> = { open: 'Open ↗', read: 'Read', drag: 'Drag', copy: 'Copy' }
  const coords = $('[data-coords]')
  window.addEventListener('pointermove', (e) => {
    const x = Math.round(e.clientX / 2) * 2, y = Math.round(e.clientY / 2) * 2
    dx(x); dy(y); rx(x); ry(y)
    coords.textContent = `X ${String(Math.round(e.clientX)).padStart(4, '0')} · Y ${String(Math.round(e.clientY)).padStart(4, '0')}`
    const t = (e.target as HTMLElement).closest<HTMLElement>('[data-cursor]')
    let text = t ? names[t.dataset.cursor!] ?? '' : ''
    if (!t && scene && !(e.target as HTMLElement).closest('a,button,input,.ticket,.term,.exit,.nav,.qa,.rules')) {
      const b = scene.screenBounds()
      if (Math.hypot(e.clientX - b.x, e.clientY - b.y) < b.r * 1.05) text = 'Poke · drag'
    }
    cur.classList.toggle('is-active', !!text)
    if (text && label.textContent !== text) label.textContent = text
  })
  window.addEventListener('pointerdown', () => cur.classList.add('is-down'))
  window.addEventListener('pointerup', () => cur.classList.remove('is-down'))
}

// ───────── buttons ─────────
function setupButtons() {
  $$('[data-scramble]').forEach((el) => {
    const text = el.textContent ?? ''
    el.closest('a,button')?.addEventListener('mouseenter', () => {
      scramble(el, text, { duration: 0.5, overwrite: true }, { speed: 0.9, revealDelay: 0.05 })
    })
  })
  if (matchMedia('(hover: none)').matches) return
  $$('[data-magnet]').forEach((el) => {
    const mx = gsap.quickTo(el, 'x', { duration: 0.5, ease: 'elastic.out(1, 0.45)' })
    const my = gsap.quickTo(el, 'y', { duration: 0.5, ease: 'elastic.out(1, 0.45)' })
    el.addEventListener('mousemove', (e) => {
      const r = el.getBoundingClientRect()
      mx((e.clientX - r.left - r.width / 2) * 0.28)
      my((e.clientY - r.top - r.height / 2) * 0.38)
    })
    el.addEventListener('mouseleave', () => { mx(0); my(0) })
  })
}

// ───────── nav bits ─────────
function setupNav() {
  const bc = $('[data-barcode]')
  const cells = Array.from({ length: 36 }, () => bc.appendChild(document.createElement('i')))
  const shuffle = () => cells.forEach((c) => {
    const r = Math.random()
    c.className = r < 0.32 ? 'off' : r < 0.42 ? 'b' : ''
  })
  shuffle()
  setInterval(shuffle, 2200)
  bc.addEventListener('mouseenter', () => {
    let n = 0
    const id = setInterval(() => { shuffle(); if (++n > 6) clearInterval(id) }, 55)
  })

  const clock = $('[data-clock]')
  const tickClock = () => (clock.textContent = `UTC ${new Date().toISOString().slice(11, 19)}`)
  tickClock()
  setInterval(tickClock, 1000)

  // the mint squares hop around now and then
  const mints = $$('.mint')
  if (!reduce) {
    setInterval(() => {
      const m = mints[Math.floor(Math.random() * mints.length)]
      gsap.to(m, {
        x: `+=${(Math.random() - 0.5) * 160}`,
        y: `+=${(Math.random() - 0.5) * 120}`,
        duration: 0.5,
        ease: 'steps(4)',
        onComplete: () => {
          const r = m.getBoundingClientRect()
          if (r.left < 0 || r.right > innerWidth || r.top < 60 || r.bottom > innerHeight) gsap.to(m, { x: 0, y: 0, duration: 0.4, ease: 'steps(3)' })
        },
      })
    }, 1900)
    window.addEventListener('pointermove', (e) => {
      const fx = (e.clientX / innerWidth - 0.5), fy = (e.clientY / innerHeight - 0.5)
      mints.forEach((m, i) => gsap.to(m, { xPercent: fx * (i + 1) * -18, yPercent: fy * (i + 1) * -18, duration: 0.6, ease: 'power3', overwrite: 'auto' }))
    })
  }

  // how many offers are open right now
  fetch(RPC_URL, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({
      jsonrpc: '2.0', id: 1, method: 'getProgramAccounts',
      // open offers only (status byte = 1), and just amount and sold (offsets 136 and 152): a sold-out offer
      // stays open until its seller closes it, and the desk doesn't count those as open either
      params: [PROGRAM_ID, {
        encoding: 'base64', dataSlice: { offset: 136, length: 24 },
        filters: [{ dataSize: 168 }, { memcmp: { offset: 0, bytes: '2' } }],
      }],
    }),
  })
    .then((r) => r.json())
    .then((j) => {
      if (!Array.isArray(j.result)) return
      const n = j.result.filter((a: { account: { data: [string, string] } }) => {
        const d = Uint8Array.from(atob(a.account.data[0]), (c) => c.charCodeAt(0))
        const v = new DataView(d.buffer)
        return v.getBigUint64(16, true) < v.getBigUint64(0, true) // sold < amount
      }).length
      if (!n) return
      const el = $('[data-offers]')
      scramble(el, `· ${n} open offer${n === 1 ? '' : 's'}`, { duration: 0.8 })
    })
    .catch(() => {})
}

// ───────── ticker ─────────
function setupTicker() {
  const track = $('[data-ticker]')
  track.innerHTML += track.innerHTML
  const loop = gsap.to(track, { xPercent: -50, duration: 22, ease: 'none', repeat: -1 })
  let dir = 1
  ScrollTrigger.create({
    trigger: document.documentElement, start: 0, end: 'max',
    onUpdate: (self) => {
      const v = self.getVelocity()
      dir = self.direction
      gsap.to(loop, { timeScale: dir * (1 + Math.min(Math.abs(v) / 260, 7)), duration: 0.2, overwrite: true })
      gsap.to(loop, { timeScale: dir, duration: 1.2, delay: 0.2, overwrite: false })
      if (scene) scene.glitch = Math.max(scene.glitch, Math.min(Math.abs(v) / 5500, 1))
    },
  })
}

// ───────── steps ─────────
function setupSteps() {
  const steps = $$('.step')
  const bars = $$('.steps__bar i')
  const count = $('[data-step-count]')
  let current = -1
  const show = (n: number) => {
    if (n === current) return
    const prev = steps[current]
    current = n
    if (prev) {
      gsap.killTweensOf(prev)
      gsap.to(prev, { opacity: 0, x: -20, duration: 0.25, ease: 'steps(4)', onComplete: () => { if (steps[current] !== prev) prev.classList.remove('is-on') } })
    }
    const el = steps[n]
    gsap.killTweensOf(el)
    el.classList.add('is-on')
    gsap.set(el, { opacity: 1, x: 0 })
    gsap.fromTo(split($('.step__title', el)).chars, { yPercent: 110, opacity: 0 }, { yPercent: 0, opacity: 1, duration: 0.7, ease: 'expo.out', stagger: 0.02 })
    gsap.fromTo($('.step__num', el), { opacity: 0 }, { opacity: 1, duration: 0.4, ease: 'steps(4)' })
    gsap.fromTo($('.step__text', el), { opacity: 0, y: 14 }, { opacity: 1, y: 0, duration: 0.6, ease: 'expo.out', delay: 0.08 })
    gsap.fromTo($$('.ticket > *', el), { opacity: 0, x: -10 }, { opacity: 1, x: 0, duration: 0.3, ease: 'steps(3)', stagger: 0.06, delay: 0.15 })
    bars.forEach((b, i) => b.classList.toggle('on', i <= n))
    scramble(count, `0${n + 1} / 04`, { duration: 0.4, overwrite: true }, { chars: '0123456789' })
  }
  ScrollTrigger.create({
    trigger: '.steps', start: 'top top', end: 'bottom bottom',
    onUpdate: (s) => show(Math.min(3, Math.floor(s.progress * 4))),
    // a jump into the middle (reload, scrollbar drag, End key) lands on the step for that spot, not on 01
    onEnter: (s) => show(Math.min(3, Math.floor(s.progress * 4))),
    onEnterBack: (s) => show(Math.min(3, Math.floor(s.progress * 4))),
  })
  show(0)

  const btn = $('[data-copy-demo]')
  btn.addEventListener('click', async () => {
    try { await navigator.clipboard.writeText(new URL(APP_URL, location.href).href) } catch { /* ignore */ }
    btn.classList.add('done')
    scramble(btn, 'Copied ✓', { duration: 0.4 })
    gsap.delayedCall(1.6, () => {
      btn.classList.remove('done')
      scramble(btn, 'Copy', { duration: 0.4 })
    })
  })
}

// ───────── the object's path down the page ─────────
let master: gsap.core.Timeline | null = null
let masterST: ScrollTrigger | null = null
function buildMaster() {
  if (!scene) return
  masterST?.kill()
  master?.kill()
  const vh = window.innerHeight
  const max = ScrollTrigger.maxScroll(window)
  const top = (s: string) => {
    const el = $(s)
    return el ? el.getBoundingClientRect().top + window.scrollY : 0
  }
  const m = mobile()
  const tl = gsap.timeline({ paused: true, defaults: { ease: 'power1.inOut' } })
  const at = (px: number, dur: number, vars: Partial<SceneState>) =>
    tl.to(state, { ...vars, duration: Math.max(1, dur) }, Math.max(0, Math.min(max, px)))

  const hero: Partial<SceneState> = m
    ? { x: 0, y: 0.2, scale: 0.78, ring: 1, ascii: 0, field: 1, morph: 0, spin: 0, tilt: 0 }
    : { x: 0, y: 0.0, scale: 1.0, ring: 1, ascii: 0, field: 1, morph: 0, spin: 0, tilt: 0 }
  tl.set(state, hero, 0)

  const sT = top('.steps')
  const sLen = $('.steps').offsetHeight - vh
  const side = m ? { x: 0, y: 0.24, scale: 0.85 } : { x: 0.22, y: -0.02, scale: 0.92 }
  at(sT - vh * 0.9, vh * 0.9, { ...side, morph: 1, ring: 0.5, field: 0.6 })
  for (let k = 1; k < 4; k++) {
    const b = sT + sLen * (k / 4)
    at(b - sLen * 0.07, sLen * 0.14, { morph: 1 + k })
  }
  // the swap: the two coins trade places
  at(sT + sLen * 0.56, sLen * 0.12, { spin: 0.5 })
  at(sT + sLen * 0.74, sLen * 0.08, { spin: 1 })

  const eT = top('.exits')
  at(eT - vh * 0.6, vh * 0.6, m ? { x: 0, y: 0.62, scale: 0.4, ascii: 1, ring: 0 } : { x: 0.3, y: 0.18, scale: 0.6, ascii: 1, ring: 0.3, field: 0.8 })
  const gT = top('.exits__grid')
  at(gT - vh * 0.7, vh * 0.4, m ? { y: 0.62 } : { y: 0.62, scale: 0.35 })

  const pT = top('.proof')
  const pos = m ? { x: 0, y: 0.3, scale: 0.55 } : { x: 0.27, y: 0.12, scale: 0.78 }
  at(pT - vh * 0.5, vh * 0.6, { ...pos, morph: 5, ascii: 0, ring: 0.45, field: 0.7, spin: 1 })
  const rT = top('.rules')
  at(rT - vh * 0.4, vh * 0.5, m ? { y: 0.62, scale: 0.3, ascii: 1, ring: 0 } : { x: 0.43, y: -0.36, scale: 0.3, ascii: 1, ring: 0 })

  const fT = top('.fee')
  at(fT - vh * 0.6, vh * 0.6, m ? { x: 0, y: -0.26, scale: 0.42, morph: 6, ascii: 0.15, ring: 0.3 } : { x: -0.3, y: -0.04, scale: 0.8, morph: 6, ascii: 0.15, ring: 0.6, spin: 1.5 })

  const qT = top('.faq')
  at(qT - vh * 0.5, vh * 0.5, m ? { y: 0.62, scale: 0.3, ascii: 1, ring: 0 } : { x: 0.38, y: 0.18, scale: 0.5, ascii: 0.55, ring: 0.2 })

  const nT = top('.end')
  at(nT - vh * 0.8, vh * 0.8, { x: 0, y: m ? 0.3 : -0.04, scale: m ? 0.5 : 1.1, ascii: 0, ring: 1, field: 1, spin: 2 })
  tl.set({}, {}, max)

  master = tl
  // a tween of the timeline's progress, scrubbed by the page scroll, so the object glides after the scroll
  masterST = ScrollTrigger.create({
    trigger: document.documentElement, start: 0, end: 'max', scrub: reduce ? true : 1.1,
    animation: tl,
  })
}

// ───────── hud section names ─────────
function setupHud() {
  const out = $('[data-section]')
  $$('[data-section-name]').forEach((sec, i) => {
    ScrollTrigger.create({
      trigger: sec, start: 'top 50%', end: 'bottom 50%',
      onToggle: (s) => {
        if (!s.isActive) return
        scramble(out, `${String(i).padStart(2, '0')} / ${sec.dataset.sectionName}`, { duration: 0.5 })
      },
    })
  })
}

// ───────── fee ─────────
function setupFee() {
  const big = $('[data-fee-big]')
  big.style.setProperty('--r', '46%')
  big.style.backgroundImage = 'radial-gradient(var(--paper) var(--r), transparent calc(var(--r) + 3%)), radial-gradient(var(--paper) var(--r), transparent calc(var(--r) + 3%))'
  gsap.to(big, {
    '--r': '14%',
    ease: 'none',
    scrollTrigger: { trigger: big, start: 'top 95%', end: 'center 45%', scrub: true },
  })
  big.addEventListener('mousemove', (e) => {
    const r = big.getBoundingClientRect()
    gsap.to(big, { backgroundPosition: `${(e.clientX - r.left) * 0.05}px ${(e.clientY - r.top) * 0.05}px, ${(e.clientX - r.left) * 0.05 + 4}px ${(e.clientY - r.top) * 0.05 + 4}px`, duration: 0.3, ease: 'steps(3)' })
  })
}

function setupFaq() {
  $$<HTMLDetailsElement>('.qa').forEach((d) => {
    d.addEventListener('toggle', () => {
      if (d.open) gsap.fromTo($('p', d), { opacity: 0, y: -8 }, { opacity: 1, y: 0, duration: 0.35, ease: 'steps(4)' })
    })
  })
}

function setupEnd() {
  const title = $('.end__title [data-split]')
  if (matchMedia('(hover: none)').matches) return
  split(title).chars.forEach((c) => {
    c.addEventListener('mouseenter', () => {
      gsap.fromTo(c, { yPercent: 0 }, { yPercent: -18, duration: 0.18, ease: 'steps(2)', yoyo: true, repeat: 1 })
      gsap.fromTo(c, { color: '#2a22ff' }, { color: '#0b0b0c', duration: 0.5, ease: 'steps(3)' })
    })
  })
  const word = $('.foot__word')
  word.addEventListener('mouseenter', () => scramble(word, 'offcurve', { duration: 0.8 }))
}

function setupScroll() {
  setupReveals()
  setupTicker()
  setupSteps()
  setupHud()
  setupFee()
  initExits()
  initProof()
  buildMaster()
  let t: number | undefined
  window.addEventListener('resize', () => {
    clearTimeout(t)
    t = window.setTimeout(() => { ScrollTrigger.refresh(); buildMaster() }, 200)
  })
  document.fonts?.ready.then(() => { ScrollTrigger.refresh(); buildMaster() })
  // Corner bits fade with the scroll. Made only once the intro has faded them in: made earlier, they would
  // take the intro's starting opacity (0) as theirs and keep everything hidden. Start and end are explicit.
  gsap.delayedCall(reduce ? 0 : 2.5, () => {
    // the ones that only make sense in the hero
    gsap.fromTo('.hero__poke, .hud__tl, .mint--a, .mint--c', { autoAlpha: 1 }, {
      autoAlpha: 0, ease: 'steps(4)', immediateRender: false,
      scrollTrigger: { trigger: '.hero', start: 'top top', end: '40% top', scrub: true },
    })
    gsap.fromTo('.mint--a, .mint--c', { autoAlpha: 0 }, {
      autoAlpha: 1, ease: 'steps(4)', immediateRender: false,
      scrollTrigger: { trigger: '.end', start: 'top 60%', end: 'top 20%', scrub: true },
    })
    // the corners step aside for the footer
    gsap.fromTo('.hud__bl, .hud__br', { autoAlpha: 1 }, {
      autoAlpha: 0, ease: 'steps(3)', immediateRender: false,
      scrollTrigger: { trigger: '.foot', start: 'top bottom', end: 'top 85%', scrub: true },
    })
    ScrollTrigger.refresh()
  })
  // the hint sits at the object's lower right
  const poke = $('.hero__poke')
  gsap.ticker.add(() => {
    if (!scene || window.scrollY > innerHeight) return
    const b = scene.screenBounds()
    poke.style.transform = `translate(${Math.round(b.x + b.r * 0.78)}px, ${Math.round(b.y + b.r * 0.95)}px)`
  })
  // the first poke hides the hint
  window.addEventListener('pointerdown', () => gsap.to('.hero__poke', { opacity: 0, duration: 0.3, ease: 'steps(3)' }), { once: true })
}

setupCursor()
setupButtons()
setupNav()
setupFaq()
setupEnd()
boot()

launchBar()
