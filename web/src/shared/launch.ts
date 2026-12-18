// The $OFF bar across the top of every page. It goes through four phases:
//   1. before the sale: counts down to the opening
//   2. during the sale: "live", counts down to the close
//   3. after the close, until the pool opens: contributors claim their $OFF and extra SOL
//   4. once the pool is live (POOL_LIVE): "$OFF is live" with the mint and a copy button
// It goes away by itself LIVE_FOR after the close, or when the visitor closes it.

const OPENS = Date.UTC(2026, 11, 17, 17, 0, 0) // Dec 17, 17:00 UTC
const CLOSES = OPENS + 24 * 3600_000 // a 24-hour sale
const LIVE_FOR = 7 * 24 * 3600_000 // the bar stays a week after the close
const SALE = 'https://leanclient.app/presales/A5yQT5pc8D9hXQkJ7pBDmzptS4PQADX1MqqGgM2PsuKQ'
const MINT = 'HrrPMWPWkKDAu36fAo29K34SRRAoecXYm63oXGH5U4cG'
/** Set to true once Finalize has opened the pool. */
const POOL_LIVE = false

type Phase = 'soon' | 'sale' | 'claim' | 'live'

/** "1d 4h", "5h 12m", "12m", "under a minute". */
function span(ms: number): string {
  const m = Math.floor(ms / 60_000)
  const d = Math.floor(m / 1440), h = Math.floor((m % 1440) / 60), min = m % 60
  if (d > 0) return `${d}d ${h}h`
  if (h > 0) return `${h}h ${min}m`
  if (min > 0) return `${min}m`
  return 'under a minute'
}

function phaseAt(t: number, live: boolean): Phase | null {
  if (t >= CLOSES + LIVE_FOR) return null
  if (t >= CLOSES) return live ? 'live' : 'claim'
  return t >= OPENS ? 'sale' : 'soon'
}

// Closing the bar hides only the phase it was closed in: someone who closed the
// countdown still sees "$OFF is live" once.
const keyFor = (p: Phase) => (p === 'soon' || p === 'sale' ? 'offcurve:launch-bar-closed' : `offcurve:launch-bar-closed:${p}`)
function closedIn(p: Phase): boolean {
  try { return localStorage.getItem(keyFor(p)) === '1' } catch { return false }
}

function markup(p: Phase, t: number): string {
  const close = `<button class="launch__x" type="button" aria-label="Close the bar">×</button>`
  if (p === 'live') {
    return `
      <div class="launch__link launch__link--ca">
        <span class="launch__text"><b>$OFF</b> is live</span>
        <span class="launch__ca">CA <span class="launch__mint">${MINT}</span><span class="launch__short">${MINT.slice(0, 4)}…${MINT.slice(-4)}</span></span>
        <button class="launch__copy" type="button" aria-label="Copy the $OFF mint address">Copy</button>
      </div>${close}`
  }
  const text = p === 'claim'
    ? `$OFF sale is <b>closed</b><span class="launch__where"> · pool opening</span>`
    : p === 'sale'
      ? `$OFF fair launch is <b>live</b> · <b>${span(CLOSES - t)}</b> left`
      : `$OFF fair launch<span class="launch__where"> on Lean Client</span> opens in <b>${span(OPENS - t)}</b>`
  const more = p === 'claim' ? '· contributors: claim your $OFF and extra SOL' : '· 1 SOL per wallet'
  const go = p === 'claim' ? 'Claim →' : 'Join →'
  return `
    <a class="launch__link" href="${SALE}" target="_blank" rel="noopener">
      <span class="launch__text">${text}</span><span class="launch__more">${more}</span>
      <span class="launch__go">${go}</span>
    </a>${close}`
}

async function copy(text: string): Promise<boolean> {
  try { await navigator.clipboard.writeText(text); return true } catch { /* fall back below */ }
  const ta = document.createElement('textarea')
  ta.value = text; ta.setAttribute('readonly', ''); ta.style.position = 'fixed'; ta.style.opacity = '0'
  document.body.append(ta); ta.select()
  let ok = false
  try { ok = document.execCommand('copy') } catch { ok = false }
  ta.remove()
  return ok
}

/** `now` and `live` are for tests; the site passes neither. */
export function launchBar(now: () => number = Date.now, live: boolean = POOL_LIVE): void {
  const start = phaseAt(now(), live)
  if (!start || closedIn(start)) return
  const bar = document.createElement('div')
  bar.className = 'launch mono'
  bar.setAttribute('role', 'region')
  bar.setAttribute('aria-label', '$OFF')
  document.body.prepend(bar)
  document.documentElement.classList.add('has-launch')

  let timer = 0
  let shown: Phase | null = null
  const remove = () => {
    clearInterval(timer)
    bar.remove()
    document.documentElement.classList.remove('has-launch')
  }
  const paint = () => {
    const t = now()
    const p = phaseAt(t, live)
    if (!p || (p !== shown && closedIn(p))) return remove()
    // The claim and live bars have nothing that ticks, so they are drawn once (keeping the copy feedback).
    if (p === shown && (p === 'live' || p === 'claim')) return
    shown = p
    bar.classList.toggle('is-live', p !== 'soon')
    bar.innerHTML = markup(p, t)
    bar.querySelector('.launch__x')!.addEventListener('click', () => {
      try { localStorage.setItem(keyFor(p), '1') } catch { /* private mode: closes for this visit only */ }
      remove()
    })
    const btn = bar.querySelector<HTMLButtonElement>('.launch__copy')
    btn?.addEventListener('click', async () => {
      btn.textContent = (await copy(MINT)) ? 'Copied' : 'Copy failed'
      setTimeout(() => { btn.textContent = 'Copy' }, 1600)
    })
  }
  paint()
  timer = window.setInterval(paint, 15_000)
}
