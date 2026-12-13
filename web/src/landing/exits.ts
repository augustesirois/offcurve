import gsap from 'gsap'

// An illustration, not a quote: selling a bag into a constant-product curve holding S0 SOL against T0
// tokens, against selling the same bag on the desk at today's price.
const S0 = 85
const T0 = 400e6
const SUPPLY = 1e9
const P0 = S0 / T0

const BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map((b) => (b + 0.5) / 16)

function curveOut(x: number) {
  const out = S0 - (S0 * T0) / (T0 + x)
  const after = (S0 - out) / (T0 + x)
  return { out, impact: after / P0 - 1 }
}

export function initExits() {
  const input = document.querySelector<HTMLInputElement>('#bag')!
  const pct = document.querySelector('[data-bag]')!
  const curveSol = document.querySelector('[data-curve-sol]')!
  const curveImpact = document.querySelector('[data-curve-impact]')!
  const deskSol = document.querySelector('[data-desk-sol]')!
  const deskMore = document.querySelector('[data-desk-more]')!
  const curveCv = document.querySelector<HTMLCanvasElement>('[data-chart="curve"]')!
  const deskCv = document.querySelector<HTMLCanvasElement>('[data-chart="desk"]')!

  const shown = { curve: 0, desk: 0, impact: 0, more: 0, f: 0 }
  const target = { curve: 0, desk: 0, impact: 0, more: 0, f: 0 }

  const draw = () => {
    const f = shown.f
    drawChart(curveCv, (t) => {
      const x = f * SUPPLY * t
      return 1 + curveOut(x).impact
    }, '#2a22ff', '#0b0b0c', '#edebe5')
    drawChart(deskCv, () => 1, '#19f5a6', '#19f5a6', '#0b0b0c')
    curveSol.textContent = shown.curve.toFixed(2)
    deskSol.textContent = shown.desk.toFixed(2)
    curveImpact.textContent = `${(shown.impact * 100).toFixed(1).replace('-', '−')}%`
    deskMore.textContent = `+${(shown.more * 100).toFixed(1)}%`
  }

  const update = (animate: boolean) => {
    const f = Number(input.value) / 100
    const x = f * SUPPLY
    const c = curveOut(x)
    target.f = f
    target.curve = c.out
    target.desk = x * P0
    target.impact = c.impact
    target.more = target.desk / c.out - 1
    pct.textContent = `${(f * 100).toFixed(1)}% of supply`
    gsap.to(shown, { ...target, duration: animate ? 0.6 : 0, ease: 'expo.out', onUpdate: draw, overwrite: true })
  }

  input.addEventListener('input', () => update(true))
  new ResizeObserver(() => draw()).observe(curveCv)
  update(false)
}

/** A price line in big pixels with a dithered fill under it. */
function drawChart(cv: HTMLCanvasElement, price: (t: number) => number, fill: string, line: string, bg: string) {
  const S = 5
  const w = Math.max(1, Math.floor(cv.clientWidth / S))
  const h = Math.max(1, Math.floor(cv.clientHeight / S))
  if (cv.width !== w || cv.height !== h) { cv.width = w; cv.height = h }
  const g = cv.getContext('2d')!
  g.fillStyle = bg
  g.fillRect(0, 0, w, h)
  const lo = 0.35, hi = 1.08
  const yOf = (p: number) => Math.round((1 - (p - lo) / (hi - lo)) * (h - 1))
  // dotted baseline at today's price
  g.fillStyle = line
  const y1 = yOf(1)
  for (let x = 0; x < w; x += 3) g.fillRect(x, y1, 1, 1)
  for (let x = 0; x < w; x++) {
    const t = x / (w - 1)
    const y = yOf(price(t))
    for (let yy = y + 1; yy < h; yy++) {
      const depth = (yy - y) / (h - y)
      if (1 - depth * 0.9 > BAYER[(yy % 4) * 4 + (x % 4)]) {
        g.fillStyle = fill
        g.fillRect(x, yy, 1, 1)
      }
    }
    g.fillStyle = line
    g.fillRect(x, y, 1, 1)
    g.fillRect(x, y - 1, 1, 1)
  }
}
