// Devnet checks for the OTC program: the LiteSVM scenarios, run against the deployed program with real
// mints, token accounts and the real clock, then a random run of makes, takes and cancels checked against
// the model's prices after every step.
//
//   OTC_KEYS=<folder with funder.json, program.json, feebox.json> node run.mjs [randomSteps] [seed]
//
// The folder holds keypairs and is never committed. Only devnet is ever used.

import fs from "node:fs";
import path from "node:path";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, LAMPORTS_PER_SOL,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, TOKEN_2022_PROGRAM_ID, getAssociatedTokenAddressSync, MINT_SIZE,
  createAssociatedTokenAccountIdempotentInstruction, createInitializeMint2Instruction, createMintToInstruction,
  getAccount,
} from "@solana/spl-token";

const RPC = "https://api.devnet.solana.com";
const FEE_BPS = 50n;
const OFFER_LEN = 168;
const FEE_BOX = new PublicKey("RZ3yF32zuaYMJiCYyTFxzxwG7EztTKc8RyrHBgFuKbt");
const FEE_WALLET = new PublicKey("6hy4x7KSJEAEhwTU4dMCfhdGLHnxac4fE56puqevuEXZ");

const keys = process.env.OTC_KEYS;
if (!keys) throw new Error("set OTC_KEYS");
const load = (n) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(path.join(keys, n)))));
const funder = load("funder.json");
const PROGRAM = load("program.json").publicKey;
// The public devnet RPC allows few requests a second: space them out, and back off on 429.
let last = 0;
async function slowFetch(url, init) {
  for (let wait = 2000; ; wait = Math.min(wait * 2, 30000)) {
    const gap = last + 260 - Date.now();
    if (gap > 0) await new Promise((r) => setTimeout(r, gap));
    last = Date.now();
    const res = await fetch(url, init);
    if (res.status !== 429) return res;
    await new Promise((r) => setTimeout(r, wait));
  }
}
const conn = new Connection(RPC, { commitment: "confirmed", fetch: slowFetch, disableRetryOnRateLimit: true });
const RENT_MIN = 329600n; // the program's own constant

// ---------- the model's prices ----------
const cost = (qty, price, amount) => (qty * price + amount - 1n) / amount;
const fee = (c) => (c * FEE_BPS) / 10000n;

// ---------- helpers ----------
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const u64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
const lamports = async (a) => BigInt(await conn.getBalance(a, "confirmed"));
const exists = async (a) => (await conn.getAccountInfo(a, "confirmed")) !== null;
const tokens = async (a, prog) => {
  try { return (await getAccount(conn, a, "confirmed", prog)).amount; } catch { return 0n; }
};
const authOf = (offer) => PublicKey.findProgramAddressSync([Buffer.from("offr"), offer.toBuffer()], PROGRAM);

let passed = 0, failed = 0;
const check = (name, ok) => {
  if (ok) passed++; else failed++;
  console.log(`${ok ? "ok  " : "FAIL"} ${name}`);
};

/** Send; returns { ok, err, fee } with the custom error code when refused. Refusals are also tried on chain
 *  (skipping the simulation) when `onChain` is set, to see the real runtime reject them. */
async function send(ixs, signers, { onChain = false } = {}) {
  const tx = new Transaction().add(...ixs);
  let sig;
  try {
    const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash("confirmed");
    tx.recentBlockhash = blockhash;
    tx.feePayer = signers[0].publicKey;
    tx.sign(...signers);
    sig = await conn.sendRawTransaction(tx.serialize(), { skipPreflight: onChain, preflightCommitment: "confirmed" });
    for (;;) {
      await new Promise((r) => setTimeout(r, 1500));
      const st = (await conn.getSignatureStatuses([sig])).value[0];
      if (st?.err) {
        const c = st.err?.InstructionError?.[1]?.Custom;
        return { ok: false, err: c ?? JSON.stringify(st.err) };
      }
      if (st && (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized")) return { ok: true };
      if ((await conn.getBlockHeight("confirmed")) > lastValidBlockHeight) return { ok: false, err: "expired" };
    }
  } catch (e) {
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(String(e?.message ?? e));
    return { ok: false, err: m ? parseInt(m[1], 16) : String(e?.message ?? e).slice(0, 160) };
  }
}

const made = [];
async function wallet(sol) {
  const k = Keypair.generate();
  made.push(k);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey,
    lamports: Math.round(sol * LAMPORTS_PER_SOL) })], [funder]);
  return k;
}

async function newMint(t22, freeze, decimals = 6) {
  const prog = t22 ? TOKEN_2022_PROGRAM_ID : TOKEN_PROGRAM_ID;
  const k = Keypair.generate();
  const r = await send([
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, space: MINT_SIZE,
      lamports: await conn.getMinimumBalanceForRentExemption(MINT_SIZE), programId: prog }),
    createInitializeMint2Instruction(k.publicKey, decimals, funder.publicKey, freeze ? funder.publicKey : null, prog),
  ], [funder, k]);
  if (!r.ok) throw new Error(`mint: ${r.err}`);
  return { key: k.publicKey, prog, decimals };
}

async function mintTo(mint, to, amount) {
  const r = await send([createMintToInstruction(mint.key, to, funder.publicKey, amount, [], mint.prog)], [funder]);
  if (!r.ok) throw new Error(`mint to: ${r.err}`);
}

async function tokenAccount(mint, owner, amount) {
  const a = getAssociatedTokenAddressSync(mint.key, owner, false, mint.prog);
  const r = await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, a, owner, mint.key,
    mint.prog)], [funder]);
  if (!r.ok) throw new Error(`token account: ${r.err}`);
  if (amount > 0n) await mintTo(mint, a, amount);
  return a;
}

// ---------- the program's instructions ----------

async function make(seller, mint, sellerTok, amount, price, { expiry = null, taker = null, bumpDelta = 0 } = {}) {
  const ok = Keypair.generate();
  const key = ok.publicKey;
  const [auth, b] = authOf(key);
  const vault = getAssociatedTokenAddressSync(mint.key, auth, true, mint.prog);
  const rent = await conn.getMinimumBalanceForRentExemption(OFFER_LEN);
  const flags = (expiry !== null ? 1 : 0) | (taker !== null ? 2 : 0);
  const data = Buffer.concat([Buffer.from([0, (b + bumpDelta) % 256, flags, 0, 0, 0, 0, 0]), u64(amount), u64(price),
    u64(expiry ?? 0n), (taker ?? PublicKey.default).toBuffer()]);
  const ixs = [
    SystemProgram.createAccount({ fromPubkey: seller.publicKey, newAccountPubkey: key, lamports: rent,
      space: OFFER_LEN, programId: PROGRAM }),
    createAssociatedTokenAccountIdempotentInstruction(seller.publicKey, vault, auth, mint.key, mint.prog),
    new TransactionInstruction({ programId: PROGRAM, data, keys: [
      { pubkey: seller.publicKey, isSigner: true, isWritable: true },
      { pubkey: key, isSigner: true, isWritable: true },
      { pubkey: auth, isSigner: false, isWritable: false },
      { pubkey: mint.key, isSigner: false, isWritable: false },
      { pubkey: sellerTok, isSigner: false, isWritable: true },
      { pubkey: vault, isSigner: false, isWritable: true },
      { pubkey: mint.prog, isSigner: false, isWritable: false },
    ] }),
  ];
  const r = await send(ixs, [seller, ok]);
  return { o: { key, auth, vault, seller: seller.publicKey, mint, amount, price, sold: 0n, taker, expiry }, r };
}

function takeIx(buyer, o, buyerTok, qty, maxPay, over = {}) {
  const a = { seller: o.seller, mint: o.mint.key, vault: o.vault, feeBox: FEE_BOX, tokProg: o.mint.prog, ...over };
  return new TransactionInstruction({ programId: PROGRAM,
    data: Buffer.concat([Buffer.from([1, 0, 0, 0, 0, 0, 0, 0]), u64(qty), u64(maxPay)]), keys: [
      { pubkey: buyer.publicKey, isSigner: true, isWritable: true },
      { pubkey: o.key, isSigner: false, isWritable: true },
      { pubkey: a.seller, isSigner: false, isWritable: true },
      { pubkey: o.auth, isSigner: false, isWritable: false },
      { pubkey: a.mint, isSigner: false, isWritable: false },
      { pubkey: a.vault, isSigner: false, isWritable: true },
      { pubkey: buyerTok, isSigner: false, isWritable: true },
      { pubkey: a.feeBox, isSigner: false, isWritable: true },
      { pubkey: a.tokProg, isSigner: false, isWritable: false },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ] });
}
const take = (buyer, o, buyerTok, qty, maxPay, over, opts) =>
  send([takeIx(buyer, o, buyerTok, qty, maxPay, over)], [buyer], opts);

const cancel = (signer, o, sellerTok, opts) => send([new TransactionInstruction({ programId: PROGRAM,
  data: Buffer.from([2]), keys: [
    { pubkey: signer.publicKey, isSigner: true, isWritable: true },
    { pubkey: o.key, isSigner: false, isWritable: true },
    { pubkey: o.auth, isSigner: false, isWritable: false },
    { pubkey: o.mint.key, isSigner: false, isWritable: false },
    { pubkey: o.vault, isSigner: false, isWritable: true },
    { pubkey: sellerTok, isSigner: false, isWritable: true },
    { pubkey: o.mint.prog, isSigner: false, isWritable: false },
  ] })], [signer], opts);

const sweepData = (amount) => { const d = Buffer.alloc(16); d[0] = 3; d.writeBigUInt64LE(amount, 8); return d; };
const sweep = (payer, amount, to = FEE_WALLET) => send([new TransactionInstruction({ programId: PROGRAM,
  data: sweepData(amount), keys: [
    { pubkey: FEE_BOX, isSigner: false, isWritable: true },
    { pubkey: to, isSigner: false, isWritable: true },
  ] })], [payer]);

/** A take, checked against the model: exact SOL to seller and fee box, exact tokens to the buyer. */
async function takeChecked(label, buyer, o, buyerTok, qty, extraMax = 0n) {
  const c = cost(qty, o.price, o.amount), f = fee(c);
  const [b0, s0, f0, t0, v0] = await Promise.all([lamports(buyer.publicKey), lamports(o.seller), lamports(FEE_BOX),
    tokens(buyerTok, o.mint.prog), tokens(o.vault, o.mint.prog)]);
  const r = await take(buyer, o, buyerTok, qty, c + f + extraMax);
  const [b1, s1, f1, t1, v1] = await Promise.all([lamports(buyer.publicKey), lamports(o.seller), lamports(FEE_BOX),
    tokens(buyerTok, o.mint.prog), tokens(o.vault, o.mint.prog)]);
  const txFee = 5000n;
  const ok = r.ok && f1 - f0 === f && t1 - t0 === qty && v0 - v1 === qty && s1 - s0 === c &&
    b0 - b1 === c + f + txFee;
  check(`${label}: take ${qty} for ${c} + fee ${f}`, ok);
  if (!ok) console.log(`     r=${JSON.stringify(r)} buyer -${b0 - b1} seller +${s1 - s0} box +${f1 - f0} tokens +${t1 - t0} vault -${v0 - v1}`);
  if (r.ok) o.sold += qty;
  return r;
}

async function cancelChecked(label, seller, o, sellerTok) {
  const [s0, t0, v0, ol, vl] = await Promise.all([lamports(seller.publicKey), tokens(sellerTok, o.mint.prog),
    tokens(o.vault, o.mint.prog), lamports(o.key), lamports(o.vault)]);
  const r = await cancel(seller, o, sellerTok);
  const [s1, t1, oe, ve] = await Promise.all([lamports(seller.publicKey), tokens(sellerTok, o.mint.prog),
    exists(o.key), exists(o.vault)]);
  check(`${label}: cancel returns ${v0} tokens and ${ol + vl} lamports of rent`,
    r.ok && t1 - t0 === v0 && s1 - s0 === ol + vl - 5000n && !oe && !ve);
  return r;
}

const refused = (name, r, code) => check(`${name} is refused${code !== undefined ? ` (error ${code})` : ""}`,
  !r.ok && (code === undefined || r.err === code));

// ---------- setup ----------

async function setup() {
  const info = await conn.getAccountInfo(PROGRAM);
  if (!info?.executable) throw new Error("program not deployed");
  if (!(await exists(FEE_BOX))) {
    const box = load("feebox.json");
    const r = await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: box.publicKey,
      lamports: await conn.getMinimumBalanceForRentExemption(0), space: 0, programId: PROGRAM })], [funder, box]);
    if (!r.ok) throw new Error(`fee box: ${r.err}`);
    console.log("created the fee box");
  }
  const fb = await conn.getAccountInfo(FEE_BOX);
  check("fee box is owned by the program, with no data", fb.owner.equals(PROGRAM) && fb.data.length === 0);
}

// ---------- scenarios ----------

async function scenarios(t22) {
  const tag = t22 ? "Token-2022" : "SPL Token";
  console.log(`\n== scenarios, ${tag} ==`);
  const seller = await wallet(0.03), buyer = await wallet(0.03), thief = await wallet(0.01);
  const mint = await newMint(t22, false);
  const sellerTok = await tokenAccount(mint, seller.publicKey, 10_000_000n);
  const buyerTok = await tokenAccount(mint, buyer.publicKey, 0n);
  const thiefTok = await tokenAccount(mint, thief.publicKey, 0n);

  // a public offer: 1,000,000 units for 0.003 SOL
  const { o, r } = await make(seller, mint, sellerTok, 1_000_000n, 3_000_000n);
  check(`${tag}: make locks 1,000,000 tokens in the vault`, r.ok && (await tokens(o.vault, mint.prog)) === 1_000_000n);

  await takeChecked(tag, buyer, o, buyerTok, 333_333n);                 // rounds up for the seller
  await takeChecked(tag, buyer, o, buyerTok, 1n);                       // one unit: the smallest buy
  refused(`${tag}: max pay one lamport short`, await take(buyer, o, buyerTok, 1000n,
    cost(1000n, o.price, o.amount) + fee(cost(1000n, o.price, o.amount)) - 1n));
  refused(`${tag}: more than is left`, await take(buyer, o, buyerTok, o.amount - o.sold + 1n, 10n ** 9n));
  refused(`${tag}: zero tokens`, await take(buyer, o, buyerTok, 0n, 10n ** 9n));
  refused(`${tag}: SOL to a fake seller`, await take(buyer, o, buyerTok, 10n, 10n ** 9n, { seller: thief.publicKey }));
  refused(`${tag}: fee to a fake fee box`, await take(buyer, o, buyerTok, 10n, 10n ** 9n, { feeBox: thief.publicKey }));
  refused(`${tag}: tokens from a fake vault`, await take(buyer, o, buyerTok, 10n, 10n ** 9n, { vault: thiefTok }));
  refused(`${tag}: the wrong token program`, await take(buyer, o, buyerTok, 10n, 10n ** 9n,
    { tokProg: t22 ? TOKEN_PROGRAM_ID : TOKEN_2022_PROGRAM_ID }));
  refused(`${tag}: a thief cancels`, await cancel(thief, o, thiefTok));
  // refused on chain too, not just in simulation, and nothing moves
  const v0 = await tokens(o.vault, mint.prog);
  refused(`${tag}: a thief cancels, on chain`, await cancel(thief, o, thiefTok, { onChain: true }));
  check(`${tag}: the vault is untouched after that`, (await tokens(o.vault, mint.prog)) === v0);
  await takeChecked(tag, buyer, o, buyerTok, o.amount - o.sold);       // buy the rest
  refused(`${tag}: a take of a sold-out offer`, await take(buyer, o, buyerTok, 1n, 10n ** 9n));
  await cancelChecked(tag, seller, o, sellerTok);                       // closes the empty offer
  refused(`${tag}: a take after cancel`, await take(buyer, o, buyerTok, 1n, 10n ** 9n));

  // a private offer
  const p = await make(seller, mint, sellerTok, 500n, 1_000_000n, { taker: buyer.publicKey });
  check(`${tag}: make a private offer`, p.r.ok);
  refused(`${tag}: someone else takes a private offer`, await take(thief, p.o, thiefTok, 100n, 10n ** 9n));
  await takeChecked(`${tag} private`, buyer, p.o, buyerTok, 100n);
  // tokens sent straight to the vault come back on cancel too
  await mintTo(mint, p.o.vault, 7n);
  await cancelChecked(`${tag} private, with 7 extra tokens in the vault`, seller, p.o, sellerTok);

  // an offer that expires, on the real clock
  const now = BigInt(await conn.getBlockTime(await conn.getSlot("confirmed")));
  const e = await make(seller, mint, sellerTok, 1000n, 1_000_000n, { expiry: now + 25n });
  check(`${tag}: make an offer that expires in 25 s`, e.r.ok);
  await takeChecked(`${tag} before expiry`, buyer, e.o, buyerTok, 10n);
  console.log("     waiting 40 s for the offer to expire");
  await sleep(40_000);
  refused(`${tag}: a take after expiry`, await take(buyer, e.o, buyerTok, 10n, 10n ** 9n));
  await cancelChecked(`${tag} after expiry`, seller, e.o, sellerTok);

  // a wrong bump can't lock tokens in
  refused(`${tag}: make with a wrong bump`, (await make(seller, mint, sellerTok, 10n, 10n,
    { bumpDelta: 1 })).r);

  // a mint with a freeze authority is refused
  const fm = await newMint(t22, true);
  const fTok = await tokenAccount(fm, seller.publicKey, 1000n);
  refused(`${tag}: make with a freezable mint`, (await make(seller, fm, fTok, 1000n, 10n)).r);
}

// ---------- the random run ----------

class Rng { constructor(s) { this.s = BigInt(s) || 1n; }
  next() { this.s ^= (this.s << 13n) & 0xffffffffffffffffn; this.s ^= this.s >> 7n; this.s ^= (this.s << 17n) & 0xffffffffffffffffn; return this.s; }
  below(n) { return Number(this.next() % BigInt(n)); } }

async function randomRun(steps, seed) {
  console.log(`\n== random run: ${steps} steps, seed ${seed} ==`);
  const rng = new Rng(seed);
  const mints = [await newMint(false, false), await newMint(true, false)];
  const people = [];
  for (let i = 0; i < 3; i++) {
    const k = await wallet(0.05);
    people.push({ k, tok: [await tokenAccount(mints[0], k.publicKey, 5_000_000n),
      await tokenAccount(mints[1], k.publicKey, 5_000_000n)] });
  }
  const open = [];
  let makes = 0, takes = 0, cancels = 0, bad = 0;
  for (let i = 0; i < steps; i++) {
    const a = rng.below(10);
    if (a < 3 || open.length === 0) {
      const p = people[rng.below(3)], m = rng.below(2);
      const amount = BigInt(1 + rng.below(100_000)), price = BigInt(1 + rng.below(2_000_000));
      const priv = rng.below(4) === 0 ? people[rng.below(3)].k.publicKey : null;
      const { o, r } = await make(p.k, mints[m], p.tok[m], amount, price, { taker: priv });
      if (r.ok) { o.owner = p; o.m = m; open.push(o); makes++; } else { bad++; console.log(`     make refused: ${r.err}`); }
    } else if (a < 8) {
      const o = open[rng.below(open.length)];
      const p = people[rng.below(3)];
      const left = o.amount - o.sold;
      const qty = left === 0n ? 1n : BigInt(1 + rng.below(Number(left)));
      // a seller can't buy from their own offer: the same account twice is refused
      const allowed = (o.taker === null || o.taker.equals(p.k.publicKey)) && qty <= left &&
        !p.k.publicKey.equals(o.seller);
      if (allowed) { const r = await takeChecked(`step ${i}`, p.k, o, p.tok[o.m], qty); if (r.ok) takes++; }
      else refused(`step ${i}: a take that must fail`, await take(p.k, o, p.tok[o.m], qty, 10n ** 9n));
    } else {
      const j = rng.below(open.length), o = open[j];
      const r = await cancelChecked(`step ${i}`, o.owner.k, o, o.owner.tok[o.m]);
      if (r.ok) { open.splice(j, 1); cancels++; }
    }
  }
  for (const o of open) { await cancelChecked("cleanup", o.owner.k, o, o.owner.tok[o.m]); cancels++; }
  console.log(`     ${makes} makes, ${takes} takes, ${cancels} cancels, ${bad} unexpected make refusals`);
  check("random run: no unexpected refusals", bad === 0);
}

// ---------- main ----------

const steps = Number(process.argv[2] ?? 0), seed = Number(process.argv[3] ?? 1);
await setup();
const onlyRandom = process.env.ONLY_RANDOM === "1";
if (!onlyRandom) {
await scenarios(false);
await scenarios(true);
// anyone may sweep the amount they choose; only the fixed wallet gets paid; Solana's rent rule keeps the
// fee box's rent in it (the program never empties it)
const someone = await wallet(0.01);
const fb = await lamports(FEE_BOX), fw = await lamports(FEE_WALLET);
const out = fb > RENT_MIN ? fb - RENT_MIN : 0n;
refused("sweep to another wallet", await sweep(someone, out, someone.publicKey), 2);
refused("sweep of the whole fee box", await sweep(someone, fb), 7);
refused("sweep leaving the fee box below its rent", await sweep(someone, out + 1n));
check("refused sweeps moved nothing",
  (await lamports(FEE_BOX)) === fb && (await lamports(FEE_WALLET)) === fw);
const s = await sweep(someone, out);
check(`sweep pays ${out} lamports to the fee wallet and the fee box keeps ${fb - out}`,
  s.ok && (await lamports(FEE_WALLET)) - fw === out && (await lamports(FEE_BOX)) === fb - out);
}
if (steps > 0) await randomRun(steps, seed);
// what is left in the test wallets goes back to the funder
for (const k of made) {
  const l = await lamports(k.publicKey);
  if (l > 5000n) await send([SystemProgram.transfer({ fromPubkey: k.publicKey, toPubkey: funder.publicKey,
    lamports: l - 5000n })], [k]);
}
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
