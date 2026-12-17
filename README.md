<a href="https://offcurve.trade"><img src="docs/banner.png" alt="offcurve: OTC desk for Solana, rules proven in Lean 4" width="100%"></a>

**[Desk](https://desk.offcurve.trade)** · **[Website](https://offcurve.trade)** · **[Agents (MCP)](https://offcurve.trade/agents)** · **[@useoffcurve](https://x.com/useoffcurve)**

# Lean OTC desk: the model and its proofs

An over-the-counter desk for Solana tokens. A seller locks tokens in an offer at a fixed price in SOL.
Buyers take all of it or part of it, and each take swaps both sides in one transaction: either both
sides are paid or nothing happens. The trade never touches a bonding curve or a pool, so it doesn't
move the chart.

This repository holds three things:

- the [Lean 4](https://lean-lang.org/) model of the desk ([Otc/](Otc/));
- the proofs of its promises, which hold for **every** amount and **every** sequence of calls, by
  anyone, on any number of offers;
- the on-chain program ([Program.lean](Program.lean)), written in Lean and compiled to Solana bytecode
  by [lean-svm](https://github.com/aeyakovenko/lean-svm).

[Link.lean](Link.lean) proves parts of the program equal to the model (see below). The rest of the
program, the calls it makes to the token and System programs, and the compiled bytes are **tested**
against the model, not proven.

## The desk

| Instruction | Who | What it does |
|---|---|---|
| `make` | seller | Moves `amount` tokens into the offer's vault. Sets the price of all of them in lamports, an optional expiry and an optional named taker. |
| `take` | buyer | Pays the seller `⌈qty × price / amount⌉` lamports plus the fee, and receives `qty` tokens from the vault. The buyer names the mint and the most they will pay. |
| `cancel` | seller | Sends the whole vault back to the seller, closes the offer and returns its rent. Allowed at any time: expired or not, sold out or not. |
| `sweep` | anyone | Sends the amount the caller picks from the fee box to the fee wallet fixed in the program. It never empties the fee box, and Solana's rent rule refuses a sweep that would leave less than the box's rent. |

- **Fee:** a fixed rate in basis points, at most `capBps` (1%), set once at deploy. Fees go to a
  program-owned fee box. A plain wallet would let whoever empties it block small trades, because of
  Solana's rent rule.
- **No admin:** the rate and the fee wallet are constants in the program, and no instruction changes
  them. On mainnet the program is frozen: it has no upgrade authority, so nobody can change them
  (see [Mainnet](#mainnet)). On devnet it stays upgradeable (see
  [Devnet](#devnet)). In the model they are a `Config` that no step can change.

## What is proved

Each statement below is a Lean theorem, checked by `lake build`, with no `sorry`, no `native_decide`
and no axioms beyond Lean's standard three.

**What a run is.** A run starts with:
- no offers;
- every wallet obeying the rent rule;
- every mint's supply fitting in a `u64`.

Then it takes any steps, by anyone, in any order. A step is a successful `make`, `take`, `cancel` or
`sweep`, or something anyone can do without the program:
- send SOL or tokens to another wallet;
- send tokens or SOL straight into an offer's accounts;
- send SOL into the fee box;
- create or close a token account;
- let time pass.

### Nothing is created or lost

- `reachable_tok` ([Invariant.lean](Otc/Proofs/Invariant.lean)): every mint's total, over the
  wallets' token accounts and the offers' vaults, is the same after any run as before it.
- `reachable_sol`: the same for lamports, over the wallets, the offers' accounts and the fee box.

### Every offer stays backed and fairly paid

`reachable_inv`: after any run, every open offer satisfies the following.
- Its vault holds at least every token not yet sold.
- Its seller has been paid at least `sold × price / amount` exactly, with no rounding.
- Its amount and price are positive and fit in a `u64`.

### A take is a fair swap

`take_pays` ([Guarantees.lean](Otc/Proofs/Guarantees.lean)) says what a successful take did:
- The buyer received exactly `qty` tokens of the mint they named.
- The seller received `cost`, which satisfies `qty × price ≤ cost × amount < qty × price + amount`.
  That is at least the exact share and less than one lamport above it.
- The fee went to the fee box, and is at most 1% of `cost`.
- The buyer paid nothing beyond those two amounts, and no more than the `maxPay` they signed for.

### Nobody gets tokens without paying, or SOL without delivering

- `vault_out`: tokens leave a vault only through a `take` of that offer, which pays the seller, or
  the seller's own `cancel`.
- `sol_in`: the program pays SOL to a wallet in exactly three ways:
  - a `take` pays the offer's seller for tokens the buyer received;
  - a `cancel` gives a seller back their offer's rent;
  - a `sweep` pays the fee wallet.
- `terms_fixed`: an open offer's seller, mint, amount, price, expiry and taker never change.

### Rounding can't be gamed

- `cost_split`: splitting a purchase into pieces never costs less than buying it at once.
- `seller_paid`: once an offer is sold out, its seller has been paid at least the whole price.

### Private and expired offers

- `private_taker`: an offer with a named taker is taken only by that wallet.
- `expired_untakeable`: once the clock reaches an offer's expiry, every take of it fails.

### The fee

- `fee_le_cap`: the fee is at most `capBps` basis points of what the seller receives.
- `feeBox_out`: the fee box pays out only through `sweep`, and every lamport that leaves it goes to the fixed
  fee wallet.

### Nobody can block a cancel

- `cancel_succeeds_iff`: on any reachable state, a `cancel` of an open offer succeeds exactly when it
  is signed by the seller and the seller has a token account for the mint.
  - Anyone can create that account, and only the seller can close it.
  - Expiry, the taker, takes and donations make no difference.
  - The `u64` and rent checks inside `cancel` can never fail on a reachable state.
- `cancel_returns`: the seller gets back the whole vault, which is at least every unsold token, and
  the offer's lamports.
- `offer_closed_by`: an open offer closes only through its seller's own `cancel`.

## What the model leaves out

The proofs are about this model. The program is tied to it separately, and only where those proofs
say so.

- **Token accounts.** A wallet's token account for a mint is one balance, or absent. Token-account
  rent and transaction fees are left out.
- **Mints.** `make` refuses mints that could move, hide or freeze tokens in the vault: a freeze
  authority, a permanent delegate, transfer fees or hooks, and similar Token-2022 extensions. So the
  model moves tokens exactly as asked. That check lives in the program and is tested, not modelled.
- **Offer addresses.** An offer lives at a fresh keypair the seller makes. Nobody else can create an
  account there first, so the vault-grief bug class of
  [quicknode/solana-program-examples#234](https://github.com/quicknode/solana-program-examples/pull/234)
  can't arise. The model only needs the address to be unused.
- **SOL amounts** are unbounded in the model. All the lamports that exist fit easily in a `u64`.
- **The rent rule.** A wallet ends a transaction with 0 lamports or at least 329,600 (an empty account's rent today). The model
  applies this to every SOL transfer. So a take that would pay a seller with an empty wallet less than
  that fails. Only that seller's own small fills are affected.

## Known limits

These are by design, not hidden. None of them breaks a stated property.

- **Fees on tiny fills round down to zero.** At 0.5%, a fill paying under 200 lamports pays no fee.
  Dodging the fee that way costs far more in transaction fees than it saves.
- **Each buyer pays rounded up, on each fill.** Several small fills can cost a buyer a few lamports
  more than one big fill (`cost_split`). That is the buyer's choice, and the seller is never paid less
  than the exact share.

## The program

[Program.lean](Program.lean) is about 390 lines of Lean (with comments) that lean-svm compiles to a 12 KB program. It has a
392-byte stack frame and no heap. It uses lean-svm's call helpers for token and SOL transfers, and
[lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) v0.2.0 for lamport moves.

**Accounts.**

- **Offer.** A fresh keypair account that must sign `make`, so nobody can create or claim it first.
- **Vault.** A token account owned by the program address `["offr", offer, bump]`.
  - `make` checks that address owns the vault, with no delegate and no close authority, so nobody else
    can move the tokens out or close it.
  - `make` also proves that address can sign for the vault, with a signed transfer of 0 tokens from the
    vault to itself. (That transfer alone is not enough: a delegate can sign it too.)
  - So a wrong bump can't lock tokens in, and `cancel` can always sign.
- **Fee box.** A program-owned account at a fixed address. Only `sweep` takes lamports out, and only to
  the fixed fee wallet.
  - The caller picks the amount. The program only refuses to empty the box; Solana's rent rule refuses a
    sweep that would leave it below its rent.
  - So the program holds no rent number, and a future change in Solana's rent can't block a sweep after
    the program is frozen.
- No account may appear twice in an instruction. So the buyer can't be the seller, and the vault can't
  be anyone's own token account.

**Mints.** A mint must:
- belong to SPL Token or Token-2022;
- be initialized;
- have no freeze authority;
- not be wrapped SOL;
- list only these Token-2022 extensions: mint close authority, metadata pointer and metadata, group
  pointer and group, member pointer and member.

Everything else is refused, including extensions Token-2022 adds later.

**Deploy settings.** `FEE_BOX`, `FEE_WALLET` and `FEE_BPS` at the top of the file hold the mainnet values.
`fee_le_cap` checks the fee against the 1% cap at build time.

**Where the program allows a little more than the model:**
- A buyer may have the tokens sent to any token account of the mint.
- A seller may have a cancel's tokens sent to any token account of the mint.

The model sends both to the wallet's own token account. Each is the signer's own choice and changes no
one else's balance.

### Tests

[litesvm/](litesvm/) runs the compiled program in LiteSVM, which is Agave's runtime with the real SPL Token
and Token-2022 programs.

- **Fixed scenarios** for both token programs: the model's scenarios plus attacks.
  - Wrong mint, vault, seller, fee box or fee wallet.
  - Taking more than is left, or paying above the buyer's maximum.
  - A private offer taken by someone else, or an expired offer taken.
  - A cancel by someone other than the seller.
  - A wrong bump, or a vault owned by someone else.
  - Tokens sent straight into a vault.
- **Refused mints:** freeze authority, transfer fee, transfer hook, permanent delegate, non-transferable,
  pausable.
- **Long random runs:** six wallets and two mints make, take and cancel in random order. After every step:
  - every outcome must be what the model predicts;
  - every amount moved must be exactly the model's;
  - the totals of SOL and of each mint must be unchanged;
  - every seller must have been paid at least the exact share of what they sold.

Compute units in LiteSVM, with SPL Token:

| make | take | cancel | sweep |
|---|---|---|---|
| ~3,100 | ~4,500 | ~3,000 | ~160 |

```bash
scripts/test.sh          # proofs, axiom check, build, tests (2,000 random steps per seed)
scripts/test.sh 20000    # longer random runs
```

Rust is needed for the tests.

### What is proven about the program

[Link.lean](Link.lean) holds theorems about the program's own Lean code, the code lean-svm compiles:

- `quote_agrees`: when the program accepts a take's size and price, the model accepts the same numbers,
  and the seller gets exactly the model's price, rounded up the same way, with no 64-bit wrap-around.
  So every take the model refuses for its size or price, the program refuses too.
- `feeOf_agrees`: the program's fee is the model's fee at the deployed rate, which is within the cap.
- `takerOk_agrees`, `liveOk_agrees`: the private-taker and expiry checks are the model's. An offer can't
  be taken at its expiry second or after.
- `sweep_ok`, `sweep_moves`: the whole `sweep` instruction. Whatever accounts are passed, it moves
  exactly the amount asked for (instruction bytes 8..16) to the fixed fee wallet, and leaves the fee box
  at least 1 lamport. Nothing else changes.

[Link/Take.lean](Link/Take.lean) and [Link/Cancel.lean](Link/Cancel.lean) cover `take` and `cancel`
as whole instructions, byte by byte through lean-svm's semantics:

- `takeWith_ok`: if a take succeeds, every check held (signer, offer owner and status, the named seller,
  mint, vault and token program, the real System program and fee box, the private taker, the expiry), and
  the size and price passed `quote`. Then the buyer paid exactly the price plus the fee, the seller got
  exactly the price, the fee box exactly the fee, the vault gave exactly the tokens asked for to the
  buyer's token account, and the offer's sold count rose by that much. No other byte of memory changed,
  except the stack the calls used.
- `cancelWith_ok`: if a cancel succeeds, the seller signed and the offer was an open offer of this
  program naming that seller, mint, vault and token program. Then every token in the vault went to the
  seller's token account, the vault's and the offer's lamports all went to the seller (both end at 0),
  and the offer's 168 data bytes are zero. Nothing else changed, except the stack and the closed vault's
  own fields, which the token program may wipe.
- `take_accounts`, `cancel_accounts`: each instruction reads its accounts in order and changes nothing
  before the part above runs.

These theorems rest on stated assumptions, not hidden ones:
- the accounts lie above the stack, in input order, at least 512 bytes apart, with the vault's data
  ending before the next account and within Solana's 10 MiB, as the runtime lays them out;
- the other programs behave as specified: the token program's `TransferChecked` (lean-solana-kit's
  `TransferCheckedSpec`), its `CloseAccount` (`CloseAccountSpec`, in [Link/Close.lean](Link/Close.lean)),
  and the System program's `Transfer` (`SystemTransferSpec`, in [Link/System.lean](Link/System.lean)).
  Each spec says what a successful call may change, and nothing more.

**Not yet proven:**
- `make` as a whole instruction. Its zero-amount check calls `TransferChecked` from the vault to itself,
  which the token spec doesn't describe;
- that a cancel always succeeds. The model proves the seller can always cancel; the program proofs say
  what a successful call does, not that it succeeds;
- that the compiled bytes match the Lean code. lean-svm's compiler is not verified, and its open
  issues are listed in its repository.

## Mainnet

The program runs on mainnet at `AAhcfd2SvzhgF3TTA6t9UrtBffKgD2aLmBVn9JK3r9a9`. It is frozen: its upgrade
authority was removed on 2026-12-16, after a trial of every instruction with real SOL, so nobody can change its
code. The bytes on chain match `build/otc.so` built from this repository, sha256
`173803690a20600a89a05366afef1d7c5c8930d1a8e4194028eeda58bb30d0e0`.

- Fee box: `4nM4u1b9sRz7RYNEcgcYhGpGZ1P8N8TjQtPZXusYKARd`. Fee wallet: `7NJEQpGyq6W7bSN1G21tCncvqwjEhQjvpVa6WseuQhn8`.
- Fee: 0.5% (`FEE_BPS` = 50).

## Devnet

The program runs on devnet at `FHbMUozk9oghyZxTcdd7F3h2cPnKXekApt11qepzKYjd`. It is upgradeable there. It was
built with devnet fee addresses, so its bytes differ from the mainnet build only in those addresses; sha256
`bfedb892388f4e34fb1602de678e96b75046561ac179353a553a14d08785b750`.

- Fee box: `RZ3yF32zuaYMJiCYyTFxzxwG7EztTKc8RyrHBgFuKbt`. Fee wallet: `6hy4x7KSJEAEhwTU4dMCfhdGLHnxac4fE56puqevuEXZ`.
- An empty account's rent is 329,600 lamports today (128 bytes at 2,575 lamports a byte). So a sweep can
  take everything in the fee box above that. A client reads the rent with `getMinimumBalanceForRentExemption(0)`.
- The fee wallet must already hold at least the rent, or a small sweep fails under Solana's rent rule.
  The model has the same rule.
- lean-svm writes SBPF v3. Deploy it with Solana CLI 4.x; the 3.x CLI refuses the file.
- [devnet/run.mjs](devnet/run.mjs) runs the LiteSVM scenarios against the deployed program, with real mints,
  token accounts and the real clock, then a random run of makes, takes and cancels. Every take is checked to
  the lamport against the model's price.

```bash
cd devnet && npm install
OTC_KEYS=<folder with funder.json, program.json, feebox.json> node run.mjs 100 7
```

## Agents

[mcp/](mcp) is an MCP server that lets AI agents use the desk: find offers, sell at a fixed price, buy
with a price limit, and cancel. It returns unsigned transactions only, and its `about` tool reads the
program's code hash and upgrade authority from chain. It is hosted at `https://offcurve.trade/mcp`:

```bash
claude mcp add --transport http offcurve https://offcurve.trade/mcp
```

See [offcurve.trade/agents](https://offcurve.trade/agents) and [mcp/README.md](mcp/README.md).

## The web page

[web/](web) holds two pages: a landing page (`index.html`) and the desk itself (`app/index.html`). The desk
lists open offers, makes offers, buys all or part of one, cancels, and sweeps the fee box, with any wallet
that follows the Wallet Standard. Each transaction is simulated before the wallet is asked to sign. The live
desk at [desk.offcurve.trade](https://desk.offcurve.trade) runs on mainnet. To point a local copy at devnet, set
`PROGRAM_ID` and `CLUSTER` in [web/src/shared/config.ts](web/src/shared/config.ts), `PROGRAM_ID` in
[web/api/_rules.js](web/api/_rules.js), and the fee box and fee wallet in [web/src/app/chain.ts](web/src/app/chain.ts);
on devnet the desk can also mint a test token to try things with.

```bash
cd web && npm install
npm run dev     # http://localhost:5195, the desk at /app/
npm run build   # static files in web/dist
```

The pages talk to the chain through `/api/rpc` ([web/api/rpc.js](web/api/rpc.js)), which adds the RPC
provider's address from the server-only `HELIUS_RPC_URL`, so its key never reaches the browser. It lets
through only the calls the desk makes ([web/api/_rules.js](web/api/_rules.js)); `npm run dev` serves the
same route from `web/.env.local`.

Optional settings at build time: `VITE_RPC_URL` (skips the proxy; for tests only), `VITE_APP_URL` (where the
landing's buttons go, `/app/` by default), `VITE_LANDING_URL` and `VITE_REPO_URL`.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```bash
lake build
lake env lean scripts/CheckAxioms.lean
```

- `lake build` builds the model, the proofs and the scenarios in
  [Tests/Scenarios.lean](Tests/Scenarios.lean). A failed `#guard` fails the build.
- `CheckAxioms.lean` fails if any declaration in `Otc`, `Program` or `Link` uses an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`. A `sorry` or a `native_decide` would show up there.
- The model and its proofs use core Lean 4.36.0 only, with no Mathlib. The program needs
  lean-solana-kit v0.2.0, which brings lean-svm at commit `0b534f9`.

## Credits

The structure of these proofs follows the Lean proofs of the escrow and fundraiser examples in
[quicknode/solana-program-examples](https://github.com/quicknode/solana-program-examples) (MIT):
whole-run invariants, per-step totals, and "succeeds exactly when" theorems.

The program follows lean-svm's `DutchAuction` example and its call helpers (Apache-2.0). Its
Token-2022 extension reader follows [Decide](https://github.com/augustesirois/decide)'s.
