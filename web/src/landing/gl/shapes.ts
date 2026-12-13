// Voxel shapes the hero object morphs through, one per part of the story:
// coin → lock → arrow (share) → two coins (swap) → back-arrow (cancel) → ∀ (proofs) → coin.
// Each voxel is [x, y, z, kind]: kind 1 = plain, 2 = mint, 3 = ink.

export type Vox = [number, number, number, number]

const MINT = 2
const INK = 3

function center(v: Vox[]): Vox[] {
  let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity
  for (const [x, y] of v) {
    minX = Math.min(minX, x); maxX = Math.max(maxX, x)
    minY = Math.min(minY, y); maxY = Math.max(maxY, y)
  }
  const cx = (minX + maxX) / 2, cy = (minY + maxY) / 2
  return v.map(([x, y, z, k]) => [x - cx, y - cy, z, k])
}

function layers(x: number, y: number, zs: number[], kind = 1): Vox[] {
  return zs.map((z) => [x, y, z, kind] as Vox)
}

/** Rows read top to bottom; `#` solid, `m` mint, `.` empty. */
function bitmap(rows: string[], zs: number[], x0 = 0, y0 = 0): Vox[] {
  const out: Vox[] = []
  const h = rows.length
  rows.forEach((row, r) => {
    for (let c = 0; c < row.length; c++) {
      const ch = row[c]
      if (ch === '.' || ch === ' ') continue
      out.push(...layers(x0 + c - (row.length - 1) / 2, y0 + (h - 1) / 2 - r, zs, ch === 'm' ? MINT : ch === 'k' ? INK : 1))
    }
  })
  return out
}

const SHADES = [
  'mmmmmmmmmmmmm',
  'mmmmmm.mmmmmm',
  '.mmmm...mmmm.',
  '..mm.....mm..',
  '.............',
  '.............',
  '.k.........k.',
  '..k.......k..',
  '...kkkkkkk...',
]

function coin(R: number, emblem: string[] | null, cx = 0, emblemMint = true): Vox[] {
  const out: Vox[] = []
  const em = new Set<string>()
  if (emblem) {
    const h = emblem.length
    emblem.forEach((row, r) => {
      for (let c = 0; c < row.length; c++) {
        if (row[c] === '.') continue
        const x = Math.round(c - (row.length - 1) / 2)
        const y = Math.round((h - 1) / 2 - r)
        em.add(`${x},${y},${row[c]}`)
      }
    })
  }
  for (let x = -R; x <= R; x++) {
    for (let y = -R; y <= R; y++) {
      const r = Math.hypot(x, y)
      if (r > R + 0.35) continue
      const rim = r > R - 1.6
      out.push(...layers(cx + x, y, rim ? [-2, -1, 0, 1] : [-1, 0]))
      for (const k of ['#', 'm', 'k']) {
        if (em.has(`${x},${y},${k}`)) out.push([cx + x, y, 1, k === 'm' && emblemMint ? MINT : k === 'k' ? INK : 1])
      }
      // a raised inner ring
      if (!rim && r > R - 3.2 && r <= R - 2.2) out.push([cx + x, y, 1, 1])
    }
  }
  return out
}

function lock(): Vox[] {
  const shackle = [
    '....#########....',
    '...###########...',
    '..####.....####..',
    '..###.......###..',
    '..###.......###..',
    '..###.......###..',
    '..###.......###..',
    '..###.......###..',
  ]
  const body = [
    '#################',
    '#################',
    '#################',
    '#######mmm#######',
    '######m...m######',
    '######m...m######',
    '#######m.m#######',
    '#######m.m#######',
    '#######mmm#######',
    '#################',
    '#################',
  ]
  return center([...bitmap(shackle, [-1, 0], 0, 9.5), ...bitmap(body, [-2, -1, 0, 1], 0, 0)])
}

function arrow(): Vox[] {
  const out: Vox[] = []
  for (let x = -11; x <= 11; x++) {
    for (let y = -11; y <= 11; y++) {
      // shaft: distance to the diagonal from (-9,-9) to (7,7)
      const t = Math.max(-9, Math.min(7, (x + y) / 2))
      const d = Math.hypot(x - t, y - t)
      const shaft = d < 1.75 && x + y < 15
      const head = (y >= 8 && y <= 10 && x >= -2 && x <= 10) || (x >= 8 && x <= 10 && y >= -2 && y <= 10)
      if (shaft || head) out.push(...layers(x, y, [-1, 0, 1], head && (x + y) > 17 ? MINT : 1))
    }
  }
  return center(out)
}

function swap(): Vox[] {
  const heart = ['.m.m.', 'mmmmm', 'mmmmm', '.mmm.', '..m..']
  const dia = ['..k..', '.kkk.', 'kkkkk', '.kkk.', '..k..']
  return center([...coin(7, heart, -9), ...coin(7, dia, 9, false)])
}

function back(): Vox[] {
  const out: Vox[] = []
  for (let x = -12; x <= 12; x++) {
    for (let y = -12; y <= 12; y++) {
      const r = Math.hypot(x, y)
      const a = (Math.atan2(y, x) * 180) / Math.PI
      const ring = r > 7.2 && r < 10.6 && !(a > 18 && a < 78)
      // arrow head at the gap's end (around 80°), pointing anticlockwise
      const hx = x - 2, hy = y - 9
      const head = hy >= -4 && hy <= 4 && hx <= 0 && hx >= -5 + Math.abs(hy)
      if (ring || head) out.push(...layers(x, y, [-1, 0, 1], head ? MINT : 1))
    }
  }
  return center(out)
}

function forall(): Vox[] {
  const out: Vox[] = []
  for (let x = -11; x <= 11; x++) {
    for (let y = -12; y <= 12; y++) {
      // two strokes from the top corners (±9, 11) to the bottom (0, -11)
      const left = segDist(x, y, -9, 11, 0, -11)
      const right = segDist(x, y, 9, 11, 0, -11)
      const bar = y >= 0 && y <= 2 && Math.abs(x) <= (9 * (y + 11)) / 22 + 0.5
      if (left < 1.7 || right < 1.7 || bar) out.push(...layers(x, y, [-1, 0, 1], bar ? MINT : 1))
    }
  }
  return center(out)
}

function segDist(px: number, py: number, ax: number, ay: number, bx: number, by: number): number {
  const vx = bx - ax, vy = by - ay
  const t = Math.max(0, Math.min(1, ((px - ax) * vx + (py - ay) * vy) / (vx * vx + vy * vy)))
  return Math.hypot(px - ax - t * vx, py - ay - t * vy)
}

export function buildShapes(): Vox[][] {
  return [coin(11, SHADES), lock(), arrow(), swap(), back(), forall(), coin(11, SHADES)]
}

/** Seeded random, so the page looks the same on every load. */
export function rng(seed: number) {
  let s = seed >>> 0
  return () => {
    s = (s + 0x6d2b79f5) >>> 0
    let t = s
    t = Math.imul(t ^ (t >>> 15), t | 1)
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}
