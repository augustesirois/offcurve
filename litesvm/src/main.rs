// The OTC desk in LiteSVM (Agave's runtime, with the real SPL Token and Token-2022 programs):
//   cargo run --release --manifest-path litesvm/Cargo.toml -- build/otc.so
//
// First fixed scenarios (the same as the model's Tests/Scenarios.lean, plus attacks on accounts), then a long
// random run: many wallets make, take and cancel offers in random order, and after every step every balance
// must be exactly what the model says.

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const SOL: u64 = 1_000_000_000;
const OFFER_LEN: usize = 168;
const FEE_BPS: u64 = 50;
const RENT_MIN: u64 = 329_600; // 128 bytes at 2,575 lamports a byte, as on devnet and mainnet
const TOKEN: Address = solana_address::address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN22: Address = solana_address::address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const SYSTEM: Address = solana_address::address!("11111111111111111111111111111111");
const FEE_BOX: Address = solana_address::address!("4nM4u1b9sRz7RYNEcgcYhGpGZ1P8N8TjQtPZXusYKARd");
const FEE_WALLET: Address = solana_address::address!("7NJEQpGyq6W7bSN1G21tCncvqwjEhQjvpVa6WseuQhn8");

// ---------- the model's prices ----------

fn cost(qty: u64, price: u64, amount: u64) -> u64 {
    ((qty as u128 * price as u128 + amount as u128 - 1) / amount as u128) as u64
}

fn fee(c: u64) -> u64 {
    (c as u128 * FEE_BPS as u128 / 10000) as u64
}

// ---------- token accounts, written byte by byte ----------

/// A mint: `ext` is Token-2022's extension list (type, value length); `freeze` sets a freeze authority.
fn mint_data(decimals: u8, freeze: bool, ext: &[(u16, usize)]) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[36..44].copy_from_slice(&u64::MAX.to_le_bytes()[..8]);
    d[36..44].copy_from_slice(&(1u64 << 60).to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    if freeze {
        d[46] = 1;
        d[50..82].copy_from_slice(&[7u8; 32]);
    }
    if !ext.is_empty() {
        d.resize(165, 0);
        d.push(1); // account type: mint
        for &(t, len) in ext {
            d.extend_from_slice(&t.to_le_bytes());
            d.extend_from_slice(&(len as u16).to_le_bytes());
            d.extend(std::iter::repeat(0u8).take(len));
        }
    }
    d
}

fn token_data(mint: &Address, owner: &Address, amount: u64, t22: bool) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    if t22 {
        d.push(2); // account type: token account
    }
    d
}

fn auth_of(program: &Address, offer: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"offr", offer.as_ref()], program)
}

// ---------- the environment ----------

struct Env {
    svm: LiteSVM,
    program: Address,
    payer: Keypair,
    cu: Vec<(String, u64)>,
}

#[derive(Clone, Copy)]
struct Mint {
    key: Address,
    prog: Address,
}

#[derive(Clone, Copy)]
struct Offer {
    key: Address,
    vault: Address,
    auth: Address,
    seller: Address,
    mint: Mint,
}

impl Env {
    fn new(so: &str) -> Env {
        let mut svm = LiteSVM::new();
        // devnet and mainnet rent today: 2,575 lamports a byte (LiteSVM defaults to the old 6,960)
        let mut rent = svm.get_sysvar::<solana_rent::Rent>();
        rent.lamports_per_byte = 2_575;
        svm.set_sysvar(&rent);
        assert_eq!(rent.minimum_balance(0), RENT_MIN);
        let program = Address::new_unique();
        svm.add_program_from_file(program, so).unwrap();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000 * SOL).unwrap();
        let mut env = Env { svm, program, payer, cu: vec![] };
        let p = env.program;
        env.put(FEE_BOX, RENT_MIN, vec![], p);
        env
    }

    fn put(&mut self, a: Address, lamports: u64, data: Vec<u8>, owner: Address) {
        self.svm.set_account(a, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    }

    fn rent(&self, len: usize) -> u64 {
        self.svm.minimum_balance_for_rent_exemption(len)
    }

    fn lamports(&self, a: &Address) -> u64 {
        self.svm.get_account(a).map(|x| x.lamports).unwrap_or(0)
    }

    fn tokens(&self, a: &Address) -> u64 {
        match self.svm.get_account(a) {
            Some(x) if x.data.len() >= 72 => u64::from_le_bytes(x.data[64..72].try_into().unwrap()),
            _ => 0,
        }
    }

    fn exists(&self, a: &Address) -> bool {
        self.svm.get_account(a).map(|x| x.lamports > 0).unwrap_or(false)
    }

    fn set_time(&mut self, t: i64) {
        let mut c: Clock = self.svm.get_sysvar();
        c.unix_timestamp = t;
        self.svm.set_sysvar(&c);
    }

    fn wallet(&mut self, sol: u64) -> Keypair {
        let k = Keypair::new();
        self.svm.airdrop(&k.pubkey(), sol).unwrap();
        k
    }

    fn mint(&mut self, t22: bool, freeze: bool, ext: &[(u16, usize)]) -> Mint {
        let key = Address::new_unique();
        let prog = if t22 { TOKEN22 } else { TOKEN };
        let d = mint_data(6, freeze, ext);
        let r = self.rent(d.len());
        self.put(key, r, d, prog);
        Mint { key, prog }
    }

    fn token_account(&mut self, mint: Mint, owner: &Address, amount: u64) -> Address {
        let a = Address::new_unique();
        let d = token_data(&mint.key, owner, amount, mint.prog == TOKEN22);
        let r = self.rent(d.len());
        self.put(a, r, d, mint.prog);
        a
    }

    fn send(&mut self, label: &str, data: Vec<u8>, accounts: Vec<AccountMeta>, signers: &[&Keypair]) -> Result<u64, String> {
        let ix = Instruction { program_id: self.program, data, accounts };
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, Message::new(&[ix], Some(&self.payer.pubkey())), self.svm.latest_blockhash());
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        match res {
            Ok(meta) => {
                if !self.cu.iter().any(|(l, _)| l == label) {
                    self.cu.push((label.to_string(), meta.compute_units_consumed));
                }
                Ok(meta.compute_units_consumed)
            }
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }

    /// A fresh offer account and vault, as the seller's transaction creates them.
    fn fresh_offer(&mut self, seller: &Keypair, mint: Mint) -> (Keypair, Offer) {
        let ok = Keypair::new();
        let key = ok.pubkey();
        let r = self.rent(OFFER_LEN);
        let p = self.program;
        self.put(key, r, vec![0; OFFER_LEN], p);
        let (auth, _) = auth_of(&self.program, &key);
        let vault = self.token_account(mint, &auth, 0);
        (ok, Offer { key, vault, auth, seller: seller.pubkey(), mint })
    }

    #[allow(clippy::too_many_arguments)]
    fn make_raw(&mut self, seller: &Keypair, ok: &Keypair, o: &Offer, seller_tok: Address, bump: u8, amount: u64,
        price: u64, expiry: Option<u64>, taker: Option<Address>, offer_signs: bool) -> Result<u64, String> {
        let flags = expiry.is_some() as u8 | ((taker.is_some() as u8) << 1);
        let mut data = vec![0u8, bump, flags, 0, 0, 0, 0, 0];
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&price.to_le_bytes());
        data.extend_from_slice(&expiry.unwrap_or(0).to_le_bytes());
        data.extend_from_slice(taker.unwrap_or_default().as_ref());
        let accounts = vec![
            AccountMeta::new(seller.pubkey(), true),
            AccountMeta::new(o.key, offer_signs),
            AccountMeta::new_readonly(o.auth, false),
            AccountMeta::new_readonly(o.mint.key, false),
            AccountMeta::new(seller_tok, false),
            AccountMeta::new(o.vault, false),
            AccountMeta::new_readonly(o.mint.prog, false),
        ];
        if offer_signs { self.send("make", data, accounts, &[seller, ok]) } else { self.send("make", data, accounts, &[seller]) }
    }

    fn make(&mut self, seller: &Keypair, mint: Mint, seller_tok: Address, amount: u64, price: u64, expiry: Option<u64>,
        taker: Option<Address>) -> (Offer, Result<u64, String>) {
        let (ok, o) = self.fresh_offer(seller, mint);
        let (_, bump) = auth_of(&self.program, &o.key);
        let r = self.make_raw(seller, &ok, &o, seller_tok, bump, amount, price, expiry, taker, true);
        (o, r)
    }

    fn take_with(&mut self, buyer: &Keypair, o: &Offer, seller: Address, mint: Address, vault: Address, buyer_tok: Address,
        fee_box: Address, tok_prog: Address, qty: u64, max_pay: u64) -> Result<u64, String> {
        let mut data = vec![1u8, 0, 0, 0, 0, 0, 0, 0];
        data.extend_from_slice(&qty.to_le_bytes());
        data.extend_from_slice(&max_pay.to_le_bytes());
        let accounts = vec![
            AccountMeta::new(buyer.pubkey(), true),
            AccountMeta::new(o.key, false),
            AccountMeta::new(seller, false),
            AccountMeta::new_readonly(o.auth, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(buyer_tok, false),
            AccountMeta::new(fee_box, false),
            AccountMeta::new_readonly(tok_prog, false),
            AccountMeta::new_readonly(SYSTEM, false),
        ];
        self.send("take", data, accounts, &[buyer])
    }

    fn take(&mut self, buyer: &Keypair, o: &Offer, buyer_tok: Address, qty: u64, max_pay: u64) -> Result<u64, String> {
        self.take_with(buyer, o, o.seller, o.mint.key, o.vault, buyer_tok, FEE_BOX, o.mint.prog, qty, max_pay)
    }

    fn cancel_by(&mut self, signer: &Keypair, o: &Offer, seller_tok: Address) -> Result<u64, String> {
        let accounts = vec![
            AccountMeta::new(signer.pubkey(), true),
            AccountMeta::new(o.key, false),
            AccountMeta::new_readonly(o.auth, false),
            AccountMeta::new_readonly(o.mint.key, false),
            AccountMeta::new(o.vault, false),
            AccountMeta::new(seller_tok, false),
            AccountMeta::new_readonly(o.mint.prog, false),
        ];
        self.send("cancel", vec![2], accounts, &[signer])
    }

    fn sweep_to(&mut self, wallet: Address, amount: u64) -> Result<u64, String> {
        let accounts = vec![AccountMeta::new(FEE_BOX, false), AccountMeta::new(wallet, false)];
        let mut data = vec![3u8, 0, 0, 0, 0, 0, 0, 0];
        data.extend_from_slice(&amount.to_le_bytes());
        self.send("sweep", data, accounts, &[])
    }
}

// ---------- checks ----------

struct Report {
    passed: u32,
    failed: u32,
}

impl Report {
    fn check(&mut self, name: &str, ok: bool) {
        if ok {
            self.passed += 1;
        } else {
            self.failed += 1;
            println!("FAIL {name}");
        }
    }
}

fn err_is(r: &Result<u64, String>, code: u32) -> bool {
    matches!(r, Err(e) if e.contains(&format!("Custom({code})")))
}

// ---------- fixed scenarios ----------

fn scenarios(so: &str, t22: bool, rep: &mut Report) {
    let tag = if t22 { "2022" } else { "spl" };
    let c = |s: &str| format!("[{tag}] {s}");
    let mut env = Env::new(so);
    env.set_time(1000);
    let ext: Vec<(u16, usize)> = if t22 { vec![(18, 64), (19, 120)] } else { vec![] };
    let mint = env.mint(t22, false, &ext);
    let seller = env.wallet(10 * SOL);
    let buyer = env.wallet(5 * SOL);
    let other = env.wallet(5 * SOL);
    let s_tok = env.token_account(mint, &seller.pubkey(), 1_000_000);
    let b_tok = env.token_account(mint, &buyer.pubkey(), 0);
    let x_tok = env.token_account(mint, &other.pubkey(), 0);

    // make: 1,000,000 tokens for 2 SOL, expiring at t = 2000
    let s0 = env.lamports(&seller.pubkey());
    let (o, r) = env.make(&seller, mint, s_tok, 1_000_000, 2 * SOL, Some(2000), None);
    rep.check(&c("make succeeds"), r.is_ok());
    if r.is_err() {
        println!("  {r:?}");
        return;
    }
    rep.check(&c("make moves the tokens into the vault"), env.tokens(&s_tok) == 0 && env.tokens(&o.vault) == 1_000_000);
    rep.check(&c("make costs the seller no SOL"), env.lamports(&seller.pubkey()) == s0);

    // make again on the same account: refused
    let (_, bump) = auth_of(&env.program, &o.key);
    let s_tok2 = env.token_account(mint, &seller.pubkey(), 10);
    let fake_ok = Keypair::new();
    let r = env.make_raw(&seller, &fake_ok, &o, s_tok2, bump, 10, 10, None, None, false);
    rep.check(&c("make needs the offer's signature"), r.is_err());

    // take a quarter: 0.5 SOL to the seller, 0.0025 SOL fee
    let (b0, sl0, f0) = (env.lamports(&buyer.pubkey()), env.lamports(&seller.pubkey()), env.lamports(&FEE_BOX));
    let r = env.take(&buyer, &o, b_tok, 250_000, SOL);
    rep.check(&c("take succeeds"), r.is_ok());
    if r.is_err() {
        println!("  {r:?}");
    }
    rep.check(&c("buyer gets 250,000 tokens"), env.tokens(&b_tok) == 250_000);
    rep.check(&c("buyer pays 0.5025 SOL"), env.lamports(&buyer.pubkey()) == b0 - SOL / 2 - 2_500_000);
    rep.check(&c("seller gets 0.5 SOL"), env.lamports(&seller.pubkey()) == sl0 + SOL / 2);
    rep.check(&c("fee box gets 0.0025 SOL"), env.lamports(&FEE_BOX) == f0 + 2_500_000);

    // refused takes
    let wrong_mint = env.mint(t22, false, &ext);
    let r = env.take_with(&buyer, &o, o.seller, wrong_mint.key, o.vault, b_tok, FEE_BOX, o.mint.prog, 1, SOL);
    rep.check(&c("wrong mint refused"), err_is(&r, 2));
    let r = env.take(&buyer, &o, b_tok, 750_001, 5 * SOL);
    rep.check(&c("more than is left refused"), err_is(&r, 7));
    let r = env.take(&buyer, &o, b_tok, 250_000, SOL / 2);
    rep.check(&c("price above the buyer's max refused"), err_is(&r, 8));
    let r = env.take(&buyer, &o, b_tok, 0, SOL);
    rep.check(&c("zero quantity refused"), err_is(&r, 4));
    let r = env.take(&seller, &o, s_tok, 1, SOL);
    rep.check(&c("seller can't be the buyer"), r.is_err());
    let thief = env.wallet(SOL);
    let r = env.take_with(&buyer, &o, thief.pubkey(), o.mint.key, o.vault, b_tok, FEE_BOX, o.mint.prog, 1, SOL);
    rep.check(&c("SOL can't go to anyone but the seller"), err_is(&r, 2));
    let r = env.take_with(&buyer, &o, o.seller, o.mint.key, o.vault, b_tok, thief.pubkey(), o.mint.prog, 1000, SOL);
    rep.check(&c("fee can't go to anyone but the fee box"), err_is(&r, 10));
    let other_vault = env.token_account(mint, &o.auth, 0);
    let r = env.take_with(&buyer, &o, o.seller, o.mint.key, other_vault, b_tok, FEE_BOX, o.mint.prog, 1, SOL);
    rep.check(&c("tokens can't come from another vault"), err_is(&r, 2));

    // rounding: one token of 3 for 10 lamports costs 4
    let tiny_tok = env.token_account(mint, &seller.pubkey(), 3);
    let (t, r) = env.make(&seller, mint, tiny_tok, 3, 10, None, None);
    rep.check(&c("tiny offer made"), r.is_ok());
    let sl = env.lamports(&seller.pubkey());
    let r = env.take(&buyer, &t, b_tok, 1, 100);
    rep.check(&c("tiny take"), r.is_ok());
    rep.check(&c("one token of 3 costs 4 lamports, rounded up"), env.lamports(&seller.pubkey()) == sl + 4);

    // after the deadline: no take; the seller can still cancel and gets back everything
    env.set_time(2000);
    let r = env.take(&buyer, &o, b_tok, 1, SOL);
    rep.check(&c("expired offer refused"), err_is(&r, 6));
    let r = env.cancel_by(&other, &o, x_tok);
    rep.check(&c("only the seller cancels"), r.is_err());
    // someone sends extra tokens to the vault: they go back to the seller too
    let o_tok = env.token_account(mint, &other.pubkey(), 5);
    let _ = o_tok;
    let sl = env.lamports(&seller.pubkey());
    let rent_back = env.lamports(&o.key) + env.lamports(&o.vault);
    let r = env.cancel_by(&seller, &o, s_tok);
    rep.check(&c("cancel succeeds after expiry"), r.is_ok());
    if r.is_err() {
        println!("  {r:?}");
    }
    rep.check(&c("cancel returns every unsold token"), env.tokens(&s_tok) == 750_000);
    rep.check(&c("cancel returns the rent"), env.lamports(&seller.pubkey()) == sl + rent_back);
    rep.check(&c("cancel closes the offer and the vault"), !env.exists(&o.key) && !env.exists(&o.vault));
    let r = env.take(&buyer, &o, b_tok, 1, SOL);
    rep.check(&c("a closed offer can't be taken"), r.is_err());

    // private offer
    let p_tok = env.token_account(mint, &seller.pubkey(), 1000);
    let (p, r) = env.make(&seller, mint, p_tok, 1000, SOL, None, Some(other.pubkey()));
    rep.check(&c("private offer made"), r.is_ok());
    let r = env.take(&buyer, &p, b_tok, 1000, 2 * SOL);
    rep.check(&c("private offer refuses others"), err_is(&r, 5));
    let r = env.take(&other, &p, x_tok, 100, SOL);
    rep.check(&c("private offer accepts its taker"), r.is_ok());

    // sold out, then cancel closes it
    let r = env.take(&other, &p, x_tok, 900, SOL);
    rep.check(&c("take the rest"), r.is_ok());
    let r = env.take(&other, &p, x_tok, 1, SOL);
    rep.check(&c("sold out"), err_is(&r, 7));
    let r = env.cancel_by(&seller, &p, p_tok);
    rep.check(&c("cancel a sold-out offer"), r.is_ok() && !env.exists(&p.key));

    // tokens sent straight into a vault go back on cancel
    let d_tok = env.token_account(mint, &seller.pubkey(), 100);
    let (d, _) = env.make(&seller, mint, d_tok, 100, SOL, None, None);
    let mut acct = env.svm.get_account(&d.vault).unwrap();
    acct.data[64..72].copy_from_slice(&150u64.to_le_bytes());
    env.svm.set_account(d.vault, acct).unwrap();
    let r = env.cancel_by(&seller, &d, d_tok);
    rep.check(&c("donated tokens go back to the seller"), r.is_ok() && env.tokens(&d_tok) == 150);

    // a wrong bump: make fails, nothing is locked
    let w_tok = env.token_account(mint, &seller.pubkey(), 100);
    let (wk, w) = env.fresh_offer(&seller, mint);
    let (_, bump) = auth_of(&env.program, &w.key);
    let r = env.make_raw(&seller, &wk, &w, w_tok, bump.wrapping_sub(1), 100, SOL, None, None, true);
    rep.check(&c("wrong bump refused; tokens stay"), r.is_err() && env.tokens(&w_tok) == 100);

    // a vault owned by someone else: refused
    let (vk, mut v) = env.fresh_offer(&seller, mint);
    v.vault = env.token_account(mint, &other.pubkey(), 0);
    let (_, bump) = auth_of(&env.program, &v.key);
    let r = env.make_raw(&seller, &vk, &v, w_tok, bump, 100, SOL, None, None, true);
    rep.check(&c("vault not owned by the authority refused"), r.is_err() && env.tokens(&w_tok) == 100);

    // a vault the seller still owns, with the authority only as its delegate: the delegate can sign the empty
    // transfer, but the seller could empty the vault after make. Refused.
    // Then the authority's own vault with a delegate, or with a close authority, set by whoever built it: refused.
    for (what, owner_is_seller, delegate, close) in [
        ("vault the seller owns, authority as delegate, refused", true, true, false),
        ("authority's vault with a delegate refused", false, true, false),
        ("authority's vault with a close authority refused", false, false, true),
    ] {
        let (ak, mut a) = env.fresh_offer(&seller, mint);
        let owner = if owner_is_seller { seller.pubkey() } else { a.auth };
        let mut d = token_data(&mint.key, &owner, 0, t22);
        if delegate {
            let to = if owner_is_seller { a.auth } else { other.pubkey() };
            d[72..76].copy_from_slice(&1u32.to_le_bytes());
            d[76..108].copy_from_slice(to.as_ref());
            d[121..129].copy_from_slice(&u64::MAX.to_le_bytes());
        }
        if close {
            d[129..133].copy_from_slice(&1u32.to_le_bytes());
            d[133..165].copy_from_slice(seller.pubkey().as_ref());
        }
        let vault = Address::new_unique();
        let lam = env.rent(d.len());
        env.put(vault, lam, d, mint.prog);
        a.vault = vault;
        let (_, bump) = auth_of(&env.program, &a.key);
        let r = env.make_raw(&seller, &ak, &a, w_tok, bump, 100, SOL, None, None, true);
        rep.check(&c(what), r.is_err() && env.tokens(&w_tok) == 100 && env.tokens(&vault) == 0);
    }

    // sweep
    let fb = env.lamports(&FEE_BOX);
    let fw = env.lamports(&FEE_WALLET);
    let out = fb - RENT_MIN;
    let r = env.sweep_to(thief.pubkey(), out);
    rep.check(&c("sweep to another wallet refused"), err_is(&r, 2));
    let r = env.sweep_to(FEE_WALLET, fb);
    rep.check(&c("sweep of the whole fee box refused"), err_is(&r, 7));
    let r = env.sweep_to(FEE_WALLET, out + 1);
    rep.check(&c("sweep leaving the fee box below its rent refused (Solana's rent rule)"),
        r.is_err() && env.lamports(&FEE_BOX) == fb && env.lamports(&FEE_WALLET) == fw);
    let small = RENT_MIN / 2;
    if fw == 0 {
        let r = env.sweep_to(FEE_WALLET, small);
        rep.check(&c("a sweep leaving the empty fee wallet below its rent refused"), r.is_err());
    }
    let r = env.sweep_to(FEE_WALLET, out - small);
    rep.check(&c("a partial sweep pays the fee wallet exactly"),
        r.is_ok() && env.lamports(&FEE_WALLET) == fw + out - small && env.lamports(&FEE_BOX) == RENT_MIN + small);
    let r = env.sweep_to(FEE_WALLET, small);
    rep.check(&c("the rest of the fee box above its rent can be swept"),
        r.is_ok() && env.lamports(&FEE_WALLET) == fw + out && env.lamports(&FEE_BOX) == RENT_MIN);
}

// ---------- mints the desk refuses ----------

fn mints(so: &str, rep: &mut Report) {
    let mut env = Env::new(so);
    let seller = env.wallet(10 * SOL);
    let cases: Vec<(&str, bool, bool, Vec<(u16, usize)>, bool)> = vec![
        ("spl, freeze authority", false, true, vec![], false),
        ("2022, freeze authority", true, true, vec![(18, 64)], false),
        ("2022, transfer fee", true, false, vec![(1, 108)], false),
        ("2022, transfer hook", true, false, vec![(14, 64)], false),
        ("2022, permanent delegate", true, false, vec![(12, 32)], false),
        ("2022, non-transferable", true, false, vec![(9, 0)], false),
        ("2022, pausable", true, false, vec![(26, 33)], false),
        ("2022, metadata only", true, false, vec![(18, 64), (19, 90)], true),
        ("2022, no extensions", true, false, vec![], true),
        ("spl, plain", false, false, vec![], true),
    ];
    for (name, t22, freeze, ext, accept) in cases {
        let mint = env.mint(t22, freeze, &ext);
        let tok = env.token_account(mint, &seller.pubkey(), 100);
        let (_, r) = env.make(&seller, mint, tok, 100, SOL, None, None);
        let ok = if accept { r.is_ok() } else { err_is(&r, 3) || r.is_err() && env.tokens(&tok) == 100 };
        rep.check(&format!("mint {name}: {}", if accept { "accepted" } else { "refused" }), ok);
        if !ok {
            println!("  {r:?}");
        }
    }
}

// ---------- a long random run against the model ----------

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Live {
    o: Offer,
    amount: u64,
    price: u64,
    sold: u64,
    expiry: Option<u64>,
    taker: Option<usize>,
    seller: usize,
    paid: u64,
}

fn random_run(so: &str, steps: usize, seed: u64, rep: &mut Report) {
    let mut env = Env::new(so);
    let mut rng = Rng(seed);
    env.set_time(1000);
    let mints = [env.mint(false, false, &[]), env.mint(true, false, &[(18, 64)])];
    let n = 6;
    let wallets: Vec<Keypair> = (0..n).map(|_| env.wallet(1000 * SOL)).collect();
    let toks: Vec<[Address; 2]> = (0..n)
        .map(|i| {
            let w = wallets[i].pubkey();
            [env.token_account(mints[0], &w, 1 << 40), env.token_account(mints[1], &w, 1 << 40)]
        })
        .collect();
    let mut live: Vec<Live> = vec![];
    let mut now = 1000u64;
    let (mut makes, mut takes, mut cancels, mut refused) = (0, 0, 0, 0);
    let mut mismatches = 0;
    let total_sol = |env: &Env, live: &Vec<Live>| -> u128 {
        let mut t: u128 = env.lamports(&FEE_BOX) as u128;
        for w in &wallets {
            t += env.lamports(&w.pubkey()) as u128;
        }
        for l in live {
            t += env.lamports(&l.o.key) as u128 + env.lamports(&l.o.vault) as u128;
        }
        t
    };
    let mut sol0 = total_sol(&env, &live);
    for step in 0..steps {
        let pick = rng.below(10);
        if pick < 3 || live.is_empty() {
            // make
            let s = rng.below(n as u64) as usize;
            let m = rng.below(2) as usize;
            let small = rng.below(2) == 0;
            let amount = 1 + rng.below(if small { 10 } else { 1 << 30 });
            let cheap = rng.below(2) == 0;
            let price = 1 + rng.below(if cheap { 100 } else { 50 * SOL });
            let expiry = if rng.below(3) == 0 { Some(now + rng.below(500)) } else { None };
            let taker = if rng.below(4) == 0 { Some(rng.below(n as u64) as usize) } else { None };
            let (o, r) = env.make(&wallets[s], mints[m], toks[s][m], amount, price, expiry, taker.map(|t| wallets[t].pubkey()));
            if r.is_ok() {
                makes += 1;
                // the offer account and vault were created by the test, standing in for the seller's transaction
                sol0 += env.lamports(&o.key) as u128 + env.lamports(&o.vault) as u128;
                live.push(Live { o, amount, price, sold: 0, expiry, taker, seller: s, paid: 0 });
            } else {
                mismatches += 1;
                println!("step {step}: make failed {r:?}");
            }
        } else if pick < 8 {
            // take, by anyone, of any size (sometimes too much or too little max)
            let i = rng.below(live.len() as u64) as usize;
            let b = rng.below(n as u64) as usize;
            let l = &live[i];
            let left = l.amount - l.sold;
            let qty = if rng.below(5) == 0 { left + rng.below(3) } else { 1 + rng.below(left.max(1)) };
            let m = if l.o.mint.prog == TOKEN { 0 } else { 1 };
            let c = if qty == 0 { 0 } else { cost(qty, l.price, l.amount) };
            let f = fee(c);
            let max_pay = if rng.below(6) == 0 { (c + f).saturating_sub(1) } else { c + f + rng.below(3) };
            let expect = b != l.seller
                && qty >= 1
                && qty <= left
                && l.taker.map_or(true, |t| t == b)
                && l.expiry.map_or(true, |e| now < e)
                && c + f <= max_pay;
            let (bb, sb, fb, bt, vt) = (
                env.lamports(&wallets[b].pubkey()),
                env.lamports(&l.o.seller),
                env.lamports(&FEE_BOX),
                env.tokens(&toks[b][m]),
                env.tokens(&l.o.vault),
            );
            let o = l.o;
            let r = env.take(&wallets[b], &o, toks[b][m], qty, max_pay);
            if r.is_ok() != expect {
                mismatches += 1;
                println!("step {step}: take expected {expect}, got {r:?}");
            }
            if r.is_ok() {
                takes += 1;
                let ok = env.lamports(&wallets[b].pubkey()) == bb - c - f
                    && env.lamports(&o.seller) == sb + c
                    && env.lamports(&FEE_BOX) == fb + f
                    && env.tokens(&toks[b][m]) == bt + qty
                    && env.tokens(&o.vault) == vt - qty;
                if !ok {
                    mismatches += 1;
                    println!("step {step}: take moved the wrong amounts");
                }
                let l = &mut live[i];
                l.sold += qty;
                l.paid += c;
                // the seller is paid at least the exact share of what was sold
                if (l.paid as u128) * (l.amount as u128) < (l.sold as u128) * (l.price as u128) {
                    mismatches += 1;
                    println!("step {step}: seller underpaid");
                }
            } else {
                refused += 1;
            }
        } else if pick < 9 {
            // cancel, by the seller or someone else
            let i = rng.below(live.len() as u64) as usize;
            let who = if rng.below(4) == 0 { rng.below(n as u64) as usize } else { live[i].seller };
            let l = &live[i];
            let m = if l.o.mint.prog == TOKEN { 0 } else { 1 };
            let expect = who == l.seller;
            let (st, vt) = (env.tokens(&toks[l.seller][m]), env.tokens(&l.o.vault));
            let rent = env.lamports(&l.o.key) + env.lamports(&l.o.vault);
            let sl = env.lamports(&l.o.seller);
            let o = l.o;
            let seller_idx = l.seller;
            let r = env.cancel_by(&wallets[who], &o, toks[seller_idx][m]);
            if r.is_ok() != expect {
                mismatches += 1;
                println!("step {step}: cancel expected {expect}, got {r:?}");
            }
            if r.is_ok() {
                cancels += 1;
                let l = &live[i];
                let ok = env.tokens(&toks[seller_idx][m]) == st + vt
                    && vt >= l.amount - l.sold
                    && env.lamports(&o.seller) == sl + rent
                    && !env.exists(&o.key);
                if !ok {
                    mismatches += 1;
                    println!("step {step}: cancel returned the wrong amounts");
                }
                live.remove(i);
            } else {
                refused += 1;
            }
        } else {
            now += rng.below(200);
            env.set_time(now as i64);
        }
        // nothing created or lost: SOL (lamports of the closed accounts went to sellers) and tokens
        if total_sol(&env, &live) != sol0 {
            mismatches += 1;
            println!("step {step}: SOL total changed");
            break;
        }
    }
    for m in 0..2 {
        let mut t: u128 = 0;
        for w in &toks {
            t += env.tokens(&w[m]) as u128;
        }
        for l in &live {
            if (l.o.mint.prog == TOKEN) == (m == 0) {
                t += env.tokens(&l.o.vault) as u128;
            }
        }
        rep.check(&format!("random run: mint {m} total unchanged"), t == (n as u128) << 40);
    }
    println!("random run (seed {seed}): {steps} steps, {makes} makes, {takes} takes, {cancels} cancels, {refused} refused");
    rep.check("random run: every outcome and amount as the model says", mismatches == 0);
}

fn main() {
    let so = std::env::args().nth(1).unwrap_or("../build/otc.so".to_string());
    let steps: usize = std::env::args().nth(2).map(|s| s.parse().unwrap()).unwrap_or(2000);
    let mut rep = Report { passed: 0, failed: 0 };
    scenarios(&so, false, &mut rep);
    scenarios(&so, true, &mut rep);
    mints(&so, &mut rep);
    let mut cu = vec![];
    {
        let mut env = Env::new(&so);
        let mint = env.mint(false, false, &[]);
        let s = env.wallet(10 * SOL);
        let b = env.wallet(10 * SOL);
        let st = env.token_account(mint, &s.pubkey(), 1000);
        let bt = env.token_account(mint, &b.pubkey(), 0);
        let (o, _) = env.make(&s, mint, st, 1000, SOL, Some(5000), None);
        let _ = env.take(&b, &o, bt, 500, SOL);
        let _ = env.cancel_by(&s, &o, st);
        let out = env.lamports(&FEE_BOX).saturating_sub(RENT_MIN);
        let _ = env.sweep_to(FEE_WALLET, out);
        cu = env.cu.clone();
    }
    for seed in [1u64, 7, 42, 2026] {
        random_run(&so, steps, seed, &mut rep);
    }
    println!("compute units (SPL Token): {cu:?}");
    println!("{} passed, {} failed", rep.passed, rep.failed);
    if rep.failed > 0 {
        std::process::exit(1);
    }
}
