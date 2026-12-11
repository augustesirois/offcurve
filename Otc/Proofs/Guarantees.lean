import Otc.Proofs.Invariant

/-!
# The desk's promises

Each theorem holds on every state a run can reach (`Inv`, from `reachable_inv`), for any sequence of
calls by anyone, on any number of offers.
-/

namespace Otc

section
variable {cfg : Config} {W I : Nat}

/-! ## Rounding -/

/-- Splitting a purchase in two never costs less than buying it at once: no dust trick lowers the price. -/
theorem cost_split (o : Offer) (q₁ q₂ : Nat) (ha : 0 < o.amount) :
    cost o (q₁ + q₂) ≤ cost o q₁ + cost o q₂ := by
  have h1 := cost_mul_ge o q₁ ha
  have h2 := cost_mul_ge o q₂ ha
  have h3 := cost_mul_lt o (q₁ + q₂) ha
  have : cost o (q₁ + q₂) * o.amount < (cost o q₁ + cost o q₂ + 1) * o.amount := by
    simp only [Nat.add_mul, Nat.one_mul] at h3 ⊢
    omega
  have := Nat.lt_of_mul_lt_mul_right this
  omega

/-- The fee never exceeds the cap: at most `capBps` basis points (1%) of what the seller receives. -/
theorem fee_le_cap (c : Nat) : fee cfg c * bpsDenom ≤ c * capBps := by
  unfold fee
  have h1 := Nat.div_mul_le_self (c * cfg.feeBps) bpsDenom
  have h2 := Nat.mul_le_mul_left c cfg.feeBps_le_cap
  omega

/-! ## A take -/

/-- What a successful take did. The buyer named the mint they got, and received exactly `qty` tokens of
it. They paid the seller `cost o qty`, which is at least the exact share `qty × price / amount` and less
than one lamport above it, plus the fee to the fee box, which is within the cap; and in all no more than
`maxPay`. The offer was open to them and not expired. -/
theorem take_pays {s s' : State} {buyer : Wallet} {i : Nat} {mint : Mint} {qty maxPay : Nat}
    (hinv : Inv W I s) (h : take cfg s buyer i mint qty maxPay = .ok s') :
    ∃ o bt, s.offer i = some o ∧ mint = o.mint ∧ buyer ≠ o.seller ∧
      (∀ t, o.taker = some t → t = buyer) ∧ (∀ e, o.expiry = some e → s.now < e) ∧
      s.tok buyer o.mint = some bt ∧ s'.tok buyer o.mint = some (bt + qty) ∧
      s'.sol buyer = s.sol buyer - (cost o qty + fee cfg (cost o qty)) ∧
      cost o qty + fee cfg (cost o qty) ≤ s.sol buyer ∧
      s'.sol o.seller = s.sol o.seller + cost o qty ∧
      s'.feeBox = s.feeBox + fee cfg (cost o qty) ∧
      qty * o.price ≤ cost o qty * o.amount ∧ cost o qty * o.amount < qty * o.price + o.amount ∧
      fee cfg (cost o qty) * bpsDenom ≤ cost o qty * capBps ∧
      cost o qty + fee cfg (cost o qty) ≤ maxPay ∧
      s'.offer i = some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + cost o qty } := by
  obtain ⟨o, bt, ho, hm, hne, ht, hl, -, -, hmax, hb, hpay, -, -, -, -, rfl⟩ := take_ok h
  have hoi := (hinv.offers i o ho).2
  refine ⟨o, bt, ho, hm, hne, ?_, ?_, hb, ?_, ?_, hpay, ?_, ?_, cost_mul_ge o qty hoi.amount_pos,
    cost_mul_lt o qty hoi.amount_pos, fee_le_cap _, hmax, ?_⟩
  · intro t het; rw [het] at ht; simpa [mayTake] using ht
  · intro e hee; rw [hee] at hl; simpa [live] using hl
  all_goals simp [hne]

/-- A private offer is taken only by its named taker. -/
theorem private_taker {s s' : State} {buyer : Wallet} {i : Nat} {mint : Mint} {qty maxPay : Nat} {o : Offer}
    {t : Wallet} (hinv : Inv W I s) (ho : s.offer i = some o) (ht : o.taker = some t)
    (h : take cfg s buyer i mint qty maxPay = .ok s') : buyer = t := by
  obtain ⟨o', _, ho', -, -, htk, -⟩ := take_pays hinv h
  rw [ho] at ho'; cases ho'
  exact (htk t ht).symm

/-- An expired offer can't be taken. -/
theorem expired_untakeable {s : State} {buyer : Wallet} {i : Nat} {mint : Mint} {qty maxPay : Nat} {o : Offer}
    {e : Nat} (hinv : Inv W I s) (ho : s.offer i = some o) (he : o.expiry = some e) (hnow : e ≤ s.now) :
    ∀ s', take cfg s buyer i mint qty maxPay ≠ .ok s' := by
  intro s' h
  obtain ⟨o', _, ho', -, -, -, hlive, -⟩ := take_pays hinv h
  rw [ho] at ho'; cases ho'
  have := hlive e he; omega

/-- Over any run, an offer's seller has been paid at least the exact share of the price for everything
sold, and once it is sold out, at least the whole price. -/
theorem seller_paid {s₀ s : State} (h₀ : Init W I s₀) (h : Reachable cfg W I s₀ s) {i : Nat} {o : Offer}
    (ho : s.offer i = some o) : o.sold * o.price ≤ o.paid * o.amount ∧ (o.sold = o.amount → o.price ≤ o.paid) := by
  have hoi := ((reachable_inv h₀ h).offers i o ho).2
  refine ⟨hoi.paid_fair, fun hs => ?_⟩
  have := hoi.paid_fair
  rw [hs, Nat.mul_comm o.amount o.price] at this
  exact Nat.le_of_mul_le_mul_right this hoi.amount_pos

/-! ## Where tokens and SOL can go -/

/-- An offer's terms never change while it is open: the seller, mint, amount, price, expiry and taker a
buyer sees are the ones the seller set. -/
theorem terms_fixed {s s' : State} (h : Step cfg W I s s') {i : Nat} {o o' : Offer}
    (ho : s.offer i = some o) (ho' : s'.offer i = some o') :
    o'.seller = o.seller ∧ o'.mint = o.mint ∧ o'.amount = o.amount ∧ o'.price = o.price ∧
      o'.expiry = o.expiry ∧ o'.taker = o.taker := by
  cases h with
  | make seller j mint amount price rent expiry taker hw hj h =>
    obtain ⟨b, hn, -, -, -, -, -, -, -, -, -, rfl⟩ := make_ok h
    simp only [setOffer_offer, setSol_offer, setTok_offer] at ho'
    by_cases hij : i = j
    · subst hij; rw [ho] at hn; cases hn
    · simp only [hij, ite_false] at ho'; rw [ho] at ho'; cases ho'; simp
  | take buyer j mint qty maxPay hw h =>
    obtain ⟨p, bt, hp, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := take_ok h
    simp only [setFee_offer, setOffer_offer, setTok_offer, setSol_offer] at ho'
    by_cases hij : i = j
    · subst hij; rw [ho] at hp; cases hp; simp only [ite_true, Option.some.injEq] at ho'; subst ho'; simp
    · simp only [hij, ite_false] at ho'; rw [ho] at ho'; cases ho'; simp
  | cancel signer j h =>
    obtain ⟨p, b, hp, -, -, -, -, rfl⟩ := cancel_ok h
    simp only [setOffer_offer, setSol_offer, setTok_offer] at ho'
    by_cases hij : i = j
    · subst hij; simp at ho'
    · simp only [hij, ite_false] at ho'; rw [ho] at ho'; cases ho'; simp
  | sweep a hf h => obtain ⟨-, -, rfl⟩ := sweep_ok h; simp only [setFee_offer, setSol_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | solTransfer src dst a hs hd h =>
    obtain ⟨-, -, -, -, rfl⟩ := solTransfer_ok h; simp only [setSol_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | tokTransfer src dst m a hs hd h =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h; simp only [setTok_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | donateTok src j a hs h =>
    obtain ⟨p, bs, hp, -, -, -, rfl⟩ := donateTok_ok h
    simp only [setOffer_offer, setTok_offer] at ho'
    by_cases hij : i = j
    · subst hij; rw [ho] at hp; cases hp; simp only [ite_true, Option.some.injEq] at ho'; subst ho'; simp
    · simp only [hij, ite_false] at ho'; rw [ho] at ho'; cases ho'; simp
  | donateRent src j a hs h =>
    obtain ⟨p, hp, -, -, rfl⟩ := donateRent_ok h
    simp only [setOffer_offer, setSol_offer] at ho'
    by_cases hij : i = j
    · subst hij; rw [ho] at hp; cases hp; simp only [ite_true, Option.some.injEq] at ho'; subst ho'; simp
    · simp only [hij, ite_false] at ho'; rw [ho] at ho'; cases ho'; simp
  | donateFee src a hs h =>
    obtain ⟨-, -, rfl⟩ := donateFee_ok h; simp only [setFee_offer, setSol_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | createTok w m hw h =>
    obtain ⟨-, rfl⟩ := createTok_ok h; simp only [setTok_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | closeTok w m h =>
    obtain ⟨-, rfl⟩ := closeTok_ok h; simp only [setTok_offer] at ho'; rw [ho] at ho'; cases ho'; simp
  | tick t h =>
    obtain ⟨-, rfl⟩ := tick_ok h; simp only [setNow_offer] at ho'; rw [ho] at ho'; cases ho'; simp

/-- Tokens leave an offer's vault only through a `take` of that offer (which pays the seller, as
`take_pays` states) or the seller's own `cancel` of it (which pays the whole vault back to the seller,
as `cancel_returns` states). -/
theorem vault_out {s s' : State} (h : Step cfg W I s s') {i : Nat} {m : Mint}
    (hlt : vaultOf (s'.offer i) m < vaultOf (s.offer i) m) :
    (∃ buyer qty maxPay, take cfg s buyer i m qty maxPay = .ok s') ∨
      (∃ o, s.offer i = some o ∧ cancel s o.seller i = .ok s') := by
  cases h with
  | make seller j mint amount price rent expiry taker hw hj h =>
    obtain ⟨b, hn, -, -, -, -, -, -, -, -, -, rfl⟩ := make_ok h
    simp only [setOffer_offer, setSol_offer, setTok_offer] at hlt
    by_cases hij : i = j
    · subst hij; rw [hn] at hlt; simp at hlt
    · simp only [hij, ite_false] at hlt; omega
  | take buyer j mint qty maxPay hw h =>
    have h' := h
    obtain ⟨p, bt, hp, hpm, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := take_ok h
    simp only [setFee_offer, setOffer_offer, setTok_offer, setSol_offer] at hlt
    by_cases hij : i = j
    · subst hij
      by_cases hm : p.mint = m
      · subst hm; subst hpm; exact .inl ⟨buyer, qty, maxPay, h'⟩
      · rw [hp] at hlt; simp [hm] at hlt
    · simp only [hij, ite_false] at hlt; omega
  | cancel signer j h =>
    have h' := h
    obtain ⟨p, b, hp, hsg, -, -, -, rfl⟩ := cancel_ok h
    by_cases hij : i = j
    · subst hij; subst hsg; exact .inr ⟨p, hp, h'⟩
    · simp only [setOffer_offer, setSol_offer, setTok_offer, hij, ite_false] at hlt; omega
  | sweep a hf h => obtain ⟨-, -, rfl⟩ := sweep_ok h; simp at hlt
  | solTransfer src dst a hs hd h => obtain ⟨-, -, -, -, rfl⟩ := solTransfer_ok h; simp at hlt
  | tokTransfer src dst m' a hs hd h => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h; simp at hlt
  | donateTok src j a hs h =>
    obtain ⟨p, bs, hp, -, -, -, rfl⟩ := donateTok_ok h
    simp only [setOffer_offer, setTok_offer] at hlt
    by_cases hij : i = j
    · subst hij; rw [hp] at hlt; simp only [ite_true, vaultOf_some] at hlt; split at hlt <;> (try subst_vars) <;> omega
    · simp only [hij, ite_false] at hlt; omega
  | donateRent src j a hs h =>
    obtain ⟨p, hp, -, -, rfl⟩ := donateRent_ok h
    simp only [setOffer_offer, setSol_offer] at hlt
    by_cases hij : i = j
    · subst hij; rw [hp] at hlt; simp at hlt
    · simp only [hij, ite_false] at hlt; omega
  | donateFee src a hs h => obtain ⟨-, -, rfl⟩ := donateFee_ok h; simp at hlt
  | createTok w m' hw h => obtain ⟨-, rfl⟩ := createTok_ok h; simp at hlt
  | closeTok w m' h => obtain ⟨-, rfl⟩ := closeTok_ok h; simp at hlt
  | tick t h => obtain ⟨-, rfl⟩ := tick_ok h; simp at hlt

/-- The program pays SOL to a wallet in exactly three ways: a `take` pays an offer's seller for the
tokens the buyer received (`take_pays`), a `cancel` gives a seller back their offer's rent, and a
`sweep` pays from the fee box to the fixed fee wallet. Otherwise a wallet gains SOL only by a transfer some
other wallet signed. -/
theorem sol_in {s s' : State} (h : Step cfg W I s s') {w : Wallet} (hlt : s.sol w < s'.sol w) :
    (∃ buyer i mint qty maxPay o, s.offer i = some o ∧ o.seller = w ∧ take cfg s buyer i mint qty maxPay = .ok s') ∨
      (∃ i o, s.offer i = some o ∧ o.seller = w ∧ cancel s w i = .ok s') ∨
      (w = cfg.feeWallet ∧ ∃ a, sweep cfg s a = .ok s') ∨
      (∃ src a, src ≠ w ∧ solTransfer s src w a = .ok s') := by
  cases h with
  | make seller j mint amount price rent expiry taker hw hj h =>
    obtain ⟨b, -, -, -, -, -, -, -, -, -, -, rfl⟩ := make_ok h
    simp only [setOffer_sol, setSol_sol, setTok_sol] at hlt; split at hlt <;> (try subst_vars) <;> omega
  | take buyer j mint qty maxPay hw h =>
    have h' := h
    obtain ⟨p, bt, hp, -, hne, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := take_ok h
    simp only [setFee_sol, setOffer_sol, setTok_sol, setSol_sol] at hlt
    by_cases hw : w = p.seller
    · subst hw; exact .inl ⟨buyer, j, mint, qty, maxPay, p, hp, rfl, h'⟩
    · simp only [hw, ite_false] at hlt; split at hlt <;> (try subst_vars) <;> omega
  | cancel signer j h =>
    have h' := h
    obtain ⟨p, b, hp, hsg, -, -, -, rfl⟩ := cancel_ok h
    simp only [setOffer_sol, setSol_sol, setTok_sol] at hlt
    by_cases hw : w = p.seller
    · subst hw; subst hsg; exact .inr (.inl ⟨j, p, hp, rfl, h'⟩)
    · simp only [hw, ite_false] at hlt; omega
  | sweep a hf h =>
    have h' := h
    obtain ⟨-, -, rfl⟩ := sweep_ok h
    simp only [setFee_sol, setSol_sol] at hlt
    by_cases hw : w = cfg.feeWallet
    · exact .inr (.inr (.inl ⟨hw, a, h'⟩))
    · simp only [hw, ite_false] at hlt; omega
  | solTransfer src dst a hs hd h =>
    have h' := h
    obtain ⟨hne, -, -, -, rfl⟩ := solTransfer_ok h
    simp only [setSol_sol] at hlt
    by_cases hw : w = dst
    · subst hw; exact .inr (.inr (.inr ⟨src, a, hne, h'⟩))
    · simp only [hw, ite_false] at hlt; split at hlt <;> (try subst_vars) <;> omega
  | tokTransfer src dst m a hs hd h => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h; simp at hlt
  | donateTok src j a hs h => obtain ⟨p, bs, -, -, -, -, rfl⟩ := donateTok_ok h; simp at hlt
  | donateRent src j a hs h =>
    obtain ⟨p, -, -, -, rfl⟩ := donateRent_ok h
    simp only [setOffer_sol, setSol_sol] at hlt; split at hlt <;> (try subst_vars) <;> omega
  | donateFee src a hs h =>
    obtain ⟨-, -, rfl⟩ := donateFee_ok h
    simp only [setFee_sol, setSol_sol] at hlt; split at hlt <;> (try subst_vars) <;> omega
  | createTok w' m hw h => obtain ⟨-, rfl⟩ := createTok_ok h; simp at hlt
  | closeTok w' m h => obtain ⟨-, rfl⟩ := closeTok_ok h; simp at hlt
  | tick t h => obtain ⟨-, rfl⟩ := tick_ok h; simp at hlt

/-- The fee box only ever pays out through `sweep`, and every lamport a sweep takes out of it goes to the fixed
fee wallet. -/
theorem feeBox_out {s s' : State} (h : Step cfg W I s s') (hlt : s'.feeBox < s.feeBox) :
    (∃ a, sweep cfg s a = .ok s') ∧ s'.sol cfg.feeWallet = s.sol cfg.feeWallet + (s.feeBox - s'.feeBox) := by
  cases h with
  | sweep a hf h =>
    have h' := h
    obtain ⟨ha, -, rfl⟩ := sweep_ok h
    refine ⟨⟨a, h'⟩, ?_⟩
    simp only [setFee_sol, setSol_sol, setFee_feeBox, setSol_feeBox, ite_true]
    omega
  | make seller j mint amount price rent expiry taker hw hj h =>
    obtain ⟨b, -, -, -, -, -, -, -, -, -, -, rfl⟩ := make_ok h; simp at hlt <;> omega
  | take buyer j mint qty maxPay hw h =>
    obtain ⟨p, bt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := take_ok h; simp at hlt <;> omega
  | cancel signer j h => obtain ⟨p, b, -, -, -, -, -, rfl⟩ := cancel_ok h; simp at hlt <;> omega
  | solTransfer src dst a hs hd h => obtain ⟨-, -, -, -, rfl⟩ := solTransfer_ok h; simp at hlt <;> omega
  | tokTransfer src dst m a hs hd h => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h; simp at hlt <;> omega
  | donateTok src j a hs h => obtain ⟨p, bs, -, -, -, -, rfl⟩ := donateTok_ok h; simp at hlt <;> omega
  | donateRent src j a hs h => obtain ⟨p, -, -, -, rfl⟩ := donateRent_ok h; simp at hlt <;> omega
  | donateFee src a hs h => obtain ⟨-, -, rfl⟩ := donateFee_ok h; simp at hlt <;> omega
  | createTok w m hw h => obtain ⟨-, rfl⟩ := createTok_ok h; simp at hlt <;> omega
  | closeTok w m h => obtain ⟨-, rfl⟩ := closeTok_ok h; simp at hlt <;> omega
  | tick t h => obtain ⟨-, rfl⟩ := tick_ok h; simp at hlt <;> omega

/-! ## Cancel -/

/-- An open offer closes only through its seller's own `cancel`. -/
theorem offer_closed_by {s s' : State} (h : Step cfg W I s s') {i : Nat} {o : Offer}
    (ho : s.offer i = some o) (hc : s'.offer i = none) : cancel s o.seller i = .ok s' := by
  cases h with
  | cancel signer j h =>
    have h' := h
    obtain ⟨p, b, hp, hsg, -, -, -, rfl⟩ := cancel_ok h
    by_cases hij : i = j
    · subst hij; rw [ho] at hp; cases hp; subst hsg; exact h'
    · simp only [setOffer_offer, setSol_offer, setTok_offer, hij, ite_false] at hc; rw [ho] at hc; cases hc
  | make seller j mint amount price rent expiry taker hw hj h =>
    obtain ⟨b, -, -, -, -, -, -, -, -, -, -, rfl⟩ := make_ok h
    simp only [setOffer_offer, setSol_offer, setTok_offer] at hc
    split at hc
    · cases hc
    · rw [ho] at hc; cases hc
  | take buyer j mint qty maxPay hw h =>
    obtain ⟨p, bt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := take_ok h
    simp only [setFee_offer, setOffer_offer, setTok_offer, setSol_offer] at hc
    split at hc
    · cases hc
    · rw [ho] at hc; cases hc
  | donateTok src j a hs h =>
    obtain ⟨p, bs, -, -, -, -, rfl⟩ := donateTok_ok h
    simp only [setOffer_offer, setTok_offer] at hc
    split at hc
    · cases hc
    · rw [ho] at hc; cases hc
  | donateRent src j a hs h =>
    obtain ⟨p, -, -, -, rfl⟩ := donateRent_ok h
    simp only [setOffer_offer, setSol_offer] at hc
    split at hc
    · cases hc
    · rw [ho] at hc; cases hc
  | sweep a hf h => obtain ⟨-, -, rfl⟩ := sweep_ok h; simp only [setFee_offer, setSol_offer] at hc; rw [ho] at hc; cases hc
  | solTransfer src dst a hs hd h =>
    obtain ⟨-, -, -, -, rfl⟩ := solTransfer_ok h; simp only [setSol_offer] at hc; rw [ho] at hc; cases hc
  | tokTransfer src dst m a hs hd h =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h; simp only [setTok_offer] at hc; rw [ho] at hc; cases hc
  | donateFee src a hs h =>
    obtain ⟨-, -, rfl⟩ := donateFee_ok h; simp only [setFee_offer, setSol_offer] at hc; rw [ho] at hc; cases hc
  | createTok w m hw h => obtain ⟨-, rfl⟩ := createTok_ok h; simp only [setTok_offer] at hc; rw [ho] at hc; cases hc
  | closeTok w m h => obtain ⟨-, rfl⟩ := closeTok_ok h; simp only [setTok_offer] at hc; rw [ho] at hc; cases hc
  | tick t h => obtain ⟨-, rfl⟩ := tick_ok h; simp only [setNow_offer] at hc; rw [ho] at hc; cases hc

/-- Nobody can block a cancel. On any reachable state, the seller's `cancel` of their open offer
succeeds exactly when the seller has a token account for the offer's mint, which anyone can create
(`createTok` always succeeds on a missing account) and only the seller can close. Expiry, the taker,
takes and donations make no difference. -/
theorem cancel_succeeds_iff {s : State} (hinv : Inv W I s) {i : Nat} {o : Offer} (ho : s.offer i = some o)
    (signer : Wallet) :
    (∃ s', cancel s signer i = .ok s') ↔ signer = o.seller ∧ (s.tok o.seller o.mint).isSome := by
  have ⟨hi, hoi⟩ := hinv.offers i o ho
  constructor
  · rintro ⟨s', h⟩
    obtain ⟨p, b, hp, hsg, hb, -, -, -⟩ := cancel_ok h
    rw [ho] at hp; cases hp
    exact ⟨hsg, by simp [hb]⟩
  · rintro ⟨rfl, hsome⟩
    cases hb : s.tok o.seller o.mint with
    | none => rw [hb] at hsome; cases hsome
    | some b =>
    have hle := ata_vault_le_tokTotal (I := I) hoi.seller_lt hi hb ho
    have hsup := hinv.supply o.mint
    have hr := hinv.rent o.seller
    have hrg := hoi.rent_ge
    rw [rentOk_iff] at hr
    refine ⟨setOffer (setSol (setTok s o.seller o.mint (some (b + o.vault))) o.seller
      (s.sol o.seller + o.rent)) i none, ?_⟩
    rw [cancel, ho]; dsimp only
    rw [ite_eq_right (by simp), hb]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by rw [Decidable.not_not, rentOk_iff]; omega)]

/-- What a cancel returns: the whole vault, so at least every token not yet sold, goes to the seller's
token account; the offer's lamports go to the seller; the offer closes. -/
theorem cancel_returns {s s' : State} (hinv : Inv W I s) {signer : Wallet} {i : Nat} {o : Offer}
    (ho : s.offer i = some o) (h : cancel s signer i = .ok s') :
    ∃ b, s.tok o.seller o.mint = some b ∧ s'.tok o.seller o.mint = some (b + o.vault) ∧
      o.amount - o.sold ≤ o.vault ∧ s'.sol o.seller = s.sol o.seller + o.rent ∧ s'.offer i = none := by
  obtain ⟨p, b, hp, -, hb, -, -, rfl⟩ := cancel_ok h
  rw [ho] at hp; cases hp
  exact ⟨b, hb, by simp, ((hinv.offers i o ho).2).backed, by simp, by simp⟩

end

end Otc
