import './agents.css'
import { APP_URL, LANDING_URL } from '../shared/config'
import { launchBar } from '../shared/launch'

for (const a of document.querySelectorAll<HTMLAnchorElement>('[data-app-link]')) a.href = APP_URL
for (const a of document.querySelectorAll<HTMLAnchorElement>('[data-landing-link]')) a.href = LANDING_URL

for (const b of document.querySelectorAll<HTMLButtonElement>('[data-copy]')) {
  const label = b.textContent ?? 'Copy'
  b.addEventListener('click', async () => {
    const text = b.parentElement?.querySelector('[data-copy-src]')?.textContent?.trim() ?? ''
    try {
      await navigator.clipboard.writeText(text)
      b.textContent = 'Copied'
    } catch {
      b.textContent = 'Select and copy'
    }
    setTimeout(() => { b.textContent = label }, 1600)
  })
}

launchBar()
