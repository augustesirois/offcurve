# offcurve MCP

Tools for AI agents to use [offcurve](https://offcurve.trade), the Lean-proven OTC desk for Solana tokens.
Agents can find offers, sell a bag at a fixed SOL price, buy all or part of an offer, and cancel.

It returns **unsigned transactions only**. It never asks for, holds or accepts a private key. The user's
own wallet signs every transaction.

## Connect (hosted)

The hosted server is at `https://offcurve.trade/mcp` (Streamable HTTP, no sign-in, mainnet). It only
reads and builds: it cannot sign or send.

```bash
claude mcp add --transport http offcurve https://offcurve.trade/mcp
codex mcp add offcurve --url https://offcurve.trade/mcp
```

More at [offcurve.trade/agents](https://offcurve.trade/agents).

## Run it yourself (stdio)

The local server has the same tools plus `send_signed_transaction`, and runs on mainnet or devnet with
your own RPC.

```json
{
  "mcpServers": {
    "offcurve": {
      "command": "node",
      "args": ["/path/to/offcurve/mcp/src/server.mjs"],
      "env": { "OFFCURVE_NETWORK": "mainnet" }
    }
  }
}
```

Run `npm install` in `mcp/` first. Settings:

- `OFFCURVE_NETWORK`: `mainnet` (default) or `devnet`.
- `OFFCURVE_RPC_URL`: an RPC of your own. The default is the public one for the network, which is
  rate-limited.

## Tools

| Tool | What it does |
|---|---|
| `about` | Program address, code hash and upgrade authority read live from chain, the repo, and the proven theorems |
| `list_offers` | Open offers, cheapest per token first. Filters: `mint`, `seller`, `max_price_per_token_sol` |
| `my_offers` | Every open offer of a wallet |
| `get_offer` | One offer |
| `token_info` | Whether the desk takes a token, with its decimals and supply |
| `quote` | The exact cost of buying some or all of an offer, fee included |
| `make_offer` | Unsigned: escrow tokens at a fixed price (`price_per_token_sol` or `total_price_sol`) |
| `buy` | Unsigned: buy from an offer. `max_total_sol` is required |
| `cancel_offer` | Unsigned: close an offer, getting back the unsold tokens and the rent |
| `send_signed_transaction` | Local server only. Sends a transaction the user's wallet already signed. It accepts only transactions that call offcurve |

`make_offer` returns a transaction already signed by a fresh, one-off offer key made on the spot,
because the offer account has to sign its own creation. That key controls nothing afterwards and is
thrown away. The seller's wallet adds the only signature that moves anything.

Every transaction is simulated before it is returned, and the result is in `simulation`.

## Safety habits built in

- **No keys.** There are no signing tools and no key settings.
- **Token names are untrusted.** Names and symbols come back as `untrusted_label` or `untrusted_symbol`,
  stripped of control characters. Identify a token by its mint.
- **Price limits.** `buy` refuses when the price plus the fee is over `max_total_sol`, and signs the
  exact total as the program's on-chain maximum. `make_offer` echoes the exact total and per-token price.

## Check the program first

On mainnet the program is **frozen**: it has no upgrade authority, so nobody can change its code. (The
devnet copy stays upgradeable.) `about` reads this from chain.

With the Lean MCP, check it before trading:

```
evaluate_program {
  program: "AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9",
  require_frozen: true,
  code_sha256: "173803690a20600a89a05366afef1d7c5c8930d1a8e4194028eeda58bb30d0e0"
}
```

Or rebuild it yourself from the repository with `scripts/test.sh`, and compare the sha256 of `build/otc.so`.

## Layout

- `src/tools.mjs`: the tools, shared by both servers.
- `src/server.mjs`: the local server (stdio).
- `src/http.mjs` and `src/vercel.mjs`: the hosted server, stateless. `npm run bundle` builds it into one
  file, `dist/mcp.mjs`, which is deployed as `api/mcp.mjs` on the site.
