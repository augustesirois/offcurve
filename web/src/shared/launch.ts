// The $OFF fair-launch bar across the top of every page. It counts down to the opening, then to the
// close, and goes away by itself once the sale ends (or when the visitor closes it).

const OPENS = Date.UTC(2026, 11, 17, 17, 0, 0) // Dec 17, 17:00 UTC
const CLOSES = OPENS + 24 * 3600_000 // a 24-hour sale
const URL = 'https://leanclient.app/presales/A5yQT5pc8D9hXQkJ7pBDmzptS4PQADX1MqqGgM2PsuKQ'
const KEY = 'offcurve:launch-bar-closed'

/** "1d 4h", "5h 12m", "12m", "under a minute". */
function span(ms: number): string {
  const m = Math.floor(ms / 60_000)
  const d = Math.floor(m / 1440), h = Math.floor((m % 1440) / 60), min = m % 60
  if (d > 0) return `${d}d ${h}h`
  if (h > 0) return `${h}h ${min}m`
  if (min > 0) return `${min}m`
  return 'under a minute'
}

function closed(): boolean {
  try { return localStorage.getItem(KEY) === '1' } catch { return false }
}

export function launchBar(now: () => number = Date.now): void {
  if (now() >= CLOSES || closed()) return
  const bar = document.createElement('div')
  bar.className = 'launch mono'
  bar.setAttribute('role', 'region')
  bar.setAttribute('aria-label', '$OFF fair launch')
  bar.innerHTML = `
    <a class="launch__link" href="${URL}" target="_blank" rel="noopener">
      <span class="launch__text"></span><span class="launch__more">· 1 SOL per wallet</span>
      <span class="launch__go">Join →</span>
    </a>
    <button class="launch__x" type="button" aria-label="Close the launch bar">×</button>`
  const text = bar.querySelector<HTMLElement>('.launch__text')!
  document.body.prepend(bar)
  document.documentElement.classList.add('has-launch')

  let timer = 0
  const remove = () => {
    clearInterval(timer)
    bar.remove()
    document.documentElement.classList.remove('has-launch')
  }
  const paint = () => {
    const t = now()
    if (t >= CLOSES) return remove()
    const live = t >= OPENS
    bar.classList.toggle('is-live', live)
    text.innerHTML = live
      ? `$OFF fair launch is <b>live</b> · <b>${span(CLOSES - t)}</b> left`
      : `$OFF fair launch<span class="launch__where"> on Lean Client</span> opens in <b>${span(OPENS - t)}</b>`
  }
  bar.querySelector('.launch__x')!.addEventListener('click', () => {
    try { localStorage.setItem(KEY, '1') } catch { /* private mode: closes for this visit only */ }
    remove()
  })
  paint()
  timer = window.setInterval(paint, 15_000)
}
