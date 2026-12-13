import gsap from 'gsap'
import { ScrollTrigger } from 'gsap/ScrollTrigger'

// What the terminal types out: real commands, real output, real theorem names from the repo.
const LINES: [string, string][] = [
  ['$ lake build', 'p'],
  ['✔ Built Otc.Model', 'g'],
  ['✔ Built Otc.Proofs.Invariant', 'g'],
  ['✔ Built Otc.Proofs.Guarantees', 'g'],
  ['✔ Built Link.Take', 'g'],
  ['✔ Built Link.Cancel', 'g'],
  ['Build completed successfully (101 jobs).', 'd'],
  ['', ''],
  ['$ lake env lean scripts/CheckAxioms.lean', 'p'],
  ['486 declarations checked:', 'g'],
  ['  only propext, Classical.choice, Quot.sound', 'g'],
  ['', ''],
  ['$ grep -rw sorry Otc Link Program.lean', 'p'],
  ['(no matches)', 'd'],
  ['', ''],
  ['-- a private offer sells only to its taker', 'd'],
  ['theorem private_taker … (ht : o.taker = some t)', 'b'],
  ['    (h : take cfg s buyer i mint qty maxPay = .ok s\') :', 'b'],
  ['    buyer = t', 'b'],
  ['', ''],
  ['-- an expired offer can\'t be taken', 'd'],
  ['theorem expired_untakeable … (hnow : e ≤ s.now) :', 'b'],
  ['    ∀ s\', take cfg s buyer i mint qty maxPay ≠ .ok s\'', 'b'],
]

const esc = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;')

export function initProof() {
  const term = document.querySelector<HTMLElement>('[data-term]')!
  let started = false
  const run = async () => {
    if (started) return
    started = true
    let html = ''
    for (const [text, cls] of LINES) {
      const speed = cls === 'p' ? 26 : 6
      for (let i = 1; i <= text.length; i += cls === 'p' ? 1 : 3) {
        term.innerHTML = html + `<span class="${cls}">${esc(text.slice(0, i))}</span><span class="term__caret"></span>`
        await wait(speed)
      }
      html += `<span class="${cls}">${esc(text)}</span>\n`
      term.innerHTML = html + '<span class="term__caret"></span>'
      await wait(cls === 'p' ? 260 : 40)
    }
  }
  ScrollTrigger.create({ trigger: term, start: 'top 80%', once: true, onEnter: run })

  document.querySelectorAll<HTMLElement>('[data-rule]').forEach((li) => {
    const tick = li.querySelector<HTMLElement>('.rules__tick')!
    ScrollTrigger.create({
      trigger: li, start: 'top 78%', once: true,
      onEnter: () => {
        gsap.to(tick, { duration: 0.6, scrambleText: { text: '[✓]', chars: '▓▒░x+' }, onComplete: () => li.classList.add('ok') })
        gsap.fromTo(li, { backgroundColor: 'rgba(42,34,255,0.25)' }, { backgroundColor: 'rgba(237,235,229,0.88)', duration: 0.8, ease: 'steps(5)' })
      },
    })
  })

  document.querySelectorAll<HTMLElement>('[data-count]').forEach((el) => {
    const n = Number(el.dataset.count)
    ScrollTrigger.create({
      trigger: el, start: 'top 85%', once: true,
      onEnter: () => {
        const o = { v: 0 }
        gsap.to(o, { v: n, duration: 1.4, ease: 'power3.out', onUpdate: () => (el.textContent = String(Math.round(o.v))) })
      },
    })
  })
}

const wait = (ms: number) => new Promise((r) => setTimeout(r, ms))
