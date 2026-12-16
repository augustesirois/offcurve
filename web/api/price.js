// GET /api/price?mint=<mint>[&amount=<base units>]: a token's market price right now, from Jupiter's price API,
// in SOL and USD; with an amount, also what selling that many through Jupiter would pay now (price impact included).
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

/** What selling `amount` base units for SOL through Jupiter would pay now, or null with no route. */
async function sellQuote(mint, amount) {
  try {
    const r = await fetch(`https://lite-api.jup.ag/swap/v1/quote?inputMint=${mint}&outputMint=${SOL}&amount=${amount}&slippageBps=50&restrictIntermediateTokens=true`)
    if (!r.ok) return null
    const q = await r.json()
    if (!/^\d+$/.test(q?.outAmount ?? '')) return null
    return { lamports: q.outAmount, impactPct: Number(q.priceImpactPct) * 100 || 0 }
  } catch {
    return null
  }
}

export default async function handler(req) {
  const q = new URL(req.url).searchParams
  const mint = q.get('mint') ?? ''
  const amount = q.get('amount') ?? ''
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(mint)) return json(400, { error: 'not a mint address' })
  if (amount && !/^[1-9]\d{0,19}$/.test(amount)) return json(400, { error: 'amount is a whole number of base units' })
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
    sell: amount ? await sellQuote(mint, amount) : undefined,
    at: Date.now(),
    source: 'Jupiter',
  }, 15)
}
