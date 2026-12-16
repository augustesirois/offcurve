// GET /api/price?mint=<mint>: a token's market price right now, from Jupiter's price API, in SOL and USD.
// The desk shows it beside the seller's price, as a guide only: offcurve never trades at it.
// Through our own server so the page keeps talking to its own origin only (CSP), and so the CDN can
// share one answer per token between everyone looking at it for 15 seconds.
export const config = { runtime: 'edge' }

const SOL = 'So11111111111111111111111111111111111111112'

const json = (status, body, maxAge = 0) =>
  new Response(JSON.stringify(body), {
    status,
    headers: {
      'content-type': 'application/json',
      'cache-control': maxAge ? `public, max-age=${maxAge}, s-maxage=${maxAge}` : 'no-store',
    },
  })

export default async function handler(req) {
  const mint = new URL(req.url).searchParams.get('mint') ?? ''
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(mint)) return json(400, { error: 'not a mint address' })
  let j
  try {
    const r = await fetch(`https://lite-api.jup.ag/price/v3?ids=${mint},${SOL}`, { headers: { accept: 'application/json' } })
    if (!r.ok) return json(502, { error: 'the price source did not answer' })
    j = await r.json()
  } catch {
    return json(502, { error: 'the price source did not answer' })
  }
  const t = j?.[mint]
  const s = j?.[SOL]
  const usd = Number(t?.usdPrice)
  const solUsd = Number(s?.usdPrice)
  // no price is an answer too: Jupiter doesn't track every token
  if (!(usd > 0) || !(solUsd > 0)) return json(200, { price: false, source: 'Jupiter' }, 60)
  return json(200, {
    price: true,
    sol: usd / solUsd, // SOL per whole token
    usd,
    solUsd,
    liquidityUsd: Number.isFinite(Number(t.liquidity)) ? Number(t.liquidity) : null,
    change24h: Number.isFinite(Number(t.priceChange24h)) ? Number(t.priceChange24h) : null,
    at: Date.now(),
    source: 'Jupiter',
  }, 15)
}
