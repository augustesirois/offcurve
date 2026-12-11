import Otc.Proofs.Ops

/-!
# What every run keeps true

A run starts from a state with no offers, where every wallet satisfies the rent rule and every mint's
supply fits in a `u64` (as the token program guarantees), and takes any steps by anyone, in any order.

* `reachable_tok`: no run creates or destroys a token: every mint's total is what it was.
* `reachable_sol`: no run creates or destroys a lamport.
* `reachable_inv`: every open offer stays well formed and backed: its vault holds at least the tokens
  not yet sold, and its seller has been paid at least the exact proportional price of what was sold.
-/

namespace Otc

/-- What holds of every open offer. -/
structure OfferInv (W : Nat) (o : Offer) : Prop where
  seller_lt : o.seller < W
  amount_pos : 0 < o.amount
  price_pos : 0 < o.price
  amount_lt : o.amount < u64Limit
  price_lt : o.price < u64Limit
  sold_le : o.sold ≤ o.amount
  /-- The vault holds at least every token not yet sold. -/
  backed : o.amount - o.sold ≤ o.vault
  rent_ge : rentMin ≤ o.rent
  /-- The seller has been paid at least `sold × price / amount`, exactly, without rounding. -/
  paid_fair : o.sold * o.price ≤ o.paid * o.amount

structure Inv (W I : Nat) (s : State) : Prop where
  offers : ∀ i o, s.offer i = some o → i < I ∧ OfferInv W o
  rent : ∀ w, rentOk (s.sol w) = true
  supply : ∀ m, tokTotal W I s m < u64Limit

/-- Where a run may start. -/
structure Init (W I : Nat) (s : State) : Prop where
  no_offers : ∀ i, s.offer i = none
  rent : ∀ w, rentOk (s.sol w) = true
  supply : ∀ m, tokTotal W I s m < u64Limit

theorem Init.inv {W I : Nat} {s : State} (h : Init W I s) : Inv W I s where
  offers i o ho := by rw [h.no_offers i] at ho; cases ho
  rent := h.rent
  supply := h.supply

/-! ## Arithmetic -/

/-- `cost` rounds up: `qty` tokens cost at least their exact share of the price. -/
theorem cost_mul_ge (o : Offer) (qty : Nat) (ha : 0 < o.amount) : qty * o.price ≤ cost o qty * o.amount := by
  unfold cost
  have h1 := Nat.div_add_mod (qty * o.price + o.amount - 1) o.amount
  have h2 := Nat.mod_lt (qty * o.price + o.amount - 1) ha
  rw [Nat.mul_comm _ o.amount]
  generalize (qty * o.price + o.amount - 1) / o.amount = q at *
  generalize (qty * o.price + o.amount - 1) % o.amount = r at *
  generalize qty * o.price = x at *
  generalize o.amount * q = y at *
  omega

/-- `cost` rounds up by less than one lamport. -/
theorem cost_mul_lt (o : Offer) (qty : Nat) (ha : 0 < o.amount) :
    cost o qty * o.amount < qty * o.price + o.amount := by
  unfold cost
  have h1 := Nat.div_add_mod (qty * o.price + o.amount - 1) o.amount
  rw [Nat.mul_comm _ o.amount]
  generalize (qty * o.price + o.amount - 1) / o.amount = q at *
  generalize (qty * o.price + o.amount - 1) % o.amount = r at *
  generalize qty * o.price = x at *
  generalize o.amount * q = y at *
  omega

theorem rentOk_iff (b : Nat) : rentOk b = true ↔ b = 0 ∨ rentMin ≤ b := by
  simp [rentOk]

/-! ## Totals under the record updates the instructions use -/

@[simp] theorem tokTotal_feeBox (W I : Nat) (s : State) (f : Nat) (m : Mint) :
    tokTotal W I (setFee s f) m = tokTotal W I s m := rfl
@[simp] theorem tokTotal_now (W I : Nat) (s : State) (t : Nat) (m : Mint) :
    tokTotal W I (setNow s t) m = tokTotal W I s m := rfl
theorem solTotal_feeBox (W I : Nat) (s : State) (f : Nat) :
    solTotal W I (setFee s f) + s.feeBox = solTotal W I s + f := by
  unfold solTotal; simp only [setFee_sol, setFee_offer, setFee_feeBox]; omega
@[simp] theorem solTotal_now (W I : Nat) (s : State) (t : Nat) :
    solTotal W I (setNow s t) = solTotal W I s := rfl

/-! ## One step -/

section
variable {cfg : Config} {W I : Nat}

theorem step_tok {s s' : State} (hinv : Inv W I s) (h : Step cfg W I s s') (m : Mint) :
    tokTotal W I s' m = tokTotal W I s m := by
  cases h with
  | make seller i mint amount price rent expiry taker hw hi h =>
    obtain ⟨b, ho, -, -, -, -, -, hb, hle, -, -, rfl⟩ := make_ok h
    have e1 := tokTotal_setOffer W I (setSol (setTok s seller mint (some (b - amount))) seller
      (s.sol seller - rent)) i
      (some { seller, mint, amount, price, sold := 0, vault := amount, rent, expiry, taker, paid := 0 }) m
    have e3 := tokTotal_setTok W I s seller mint (some (b - amount)) m
    rw [tokTotal_setSol] at e1
    simp only [setSol_offer, setTok_offer, ho, vaultOf_none, vaultOf_some, hi, ite_true, hb,
      Option.getD_some, hw, and_true] at e1 e3
    by_cases hm : mint = m
    · subst hm; simp only [ite_true] at e1 e3; omega
    · have : ¬ m = mint := fun e => hm e.symm
      simp only [hm, this, ite_false] at e1 e3; omega
  | take buyer i mint qty maxPay hw h =>
    obtain ⟨o, bt, ho, -, -, -, -, -, -, -, hb, -, -, -, hv, -, rfl⟩ := take_ok h
    have hi := (hinv.offers i o ho).1
    rw [tokTotal_feeBox]
    have e1 := tokTotal_setOffer W I (setTok (setSol (setSol s buyer (s.sol buyer - (cost o qty +
      fee cfg (cost o qty)))) o.seller (s.sol o.seller + cost o qty)) buyer o.mint (some (bt + qty))) i
      (some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + cost o qty }) m
    have e3 := tokTotal_setTok W I (setSol (setSol s buyer (s.sol buyer - (cost o qty +
      fee cfg (cost o qty)))) o.seller (s.sol o.seller + cost o qty)) buyer o.mint (some (bt + qty)) m
    rw [tokTotal_setSol, tokTotal_setSol] at e3
    simp only [setSol_offer, setTok_offer, setSol_tok, ho, vaultOf_some, hi, ite_true, hb,
      Option.getD_some, hw, and_true] at e1 e3
    by_cases hm : o.mint = m
    · subst hm; simp only [ite_true] at e1 e3; omega
    · have : ¬ m = o.mint := fun e => hm e.symm
      simp only [hm, this, ite_false] at e1 e3; omega
  | cancel signer i h =>
    obtain ⟨o, b, ho, -, hb, -, -, rfl⟩ := cancel_ok h
    have ⟨hi, hoi⟩ := hinv.offers i o ho
    have e1 := tokTotal_setOffer W I (setSol (setTok s o.seller o.mint (some (b + o.vault))) o.seller
      (s.sol o.seller + o.rent)) i none m
    have e3 := tokTotal_setTok W I s o.seller o.mint (some (b + o.vault)) m
    rw [tokTotal_setSol] at e1
    simp only [setSol_offer, setTok_offer, ho, vaultOf_none, vaultOf_some, hi, ite_true, hb,
      Option.getD_some, hoi.seller_lt, and_true] at e1 e3
    by_cases hm : o.mint = m
    · subst hm; simp only [ite_true] at e1 e3; omega
    · have : ¬ m = o.mint := fun e => hm e.symm
      simp only [hm, this, ite_false] at e1 e3; omega
  | sweep a hf h =>
    obtain ⟨-, -, rfl⟩ := sweep_ok h
    rw [tokTotal_feeBox, tokTotal_setSol]
  | solTransfer src dst a hs hd h =>
    obtain ⟨-, -, -, -, rfl⟩ := solTransfer_ok h
    rw [tokTotal_setSol, tokTotal_setSol]
  | tokTransfer src dst m' a hs hd h =>
    obtain ⟨bs, bd, hne, hbs, hbd, hle, -, rfl⟩ := tokTransfer_ok h
    have e1 := tokTotal_setTok W I (setTok s src m' (some (bs - a))) dst m' (some (bd + a)) m
    have e2 := tokTotal_setTok W I s src m' (some (bs - a)) m
    simp only [setTok_tok, hbs, hbd, Option.getD_some, hs, hd, and_true, Ne.symm hne,
      ite_false] at e1 e2
    by_cases hm : m = m'
    · subst hm; simp only [ite_true] at e1 e2; omega
    · simp only [hm, ite_false] at e1 e2; omega
  | donateTok src i a hs h =>
    obtain ⟨o, bs, ho, hb, hle, -, rfl⟩ := donateTok_ok h
    have hi := (hinv.offers i o ho).1
    have e1 := tokTotal_setOffer W I (setTok s src o.mint (some (bs - a))) i (some { o with vault := o.vault + a }) m
    have e2 := tokTotal_setTok W I s src o.mint (some (bs - a)) m
    simp only [setTok_offer, ho, vaultOf_some, hi, ite_true, hb, Option.getD_some, hs, and_true] at e1 e2
    by_cases hm : o.mint = m
    · subst hm; simp only [ite_true] at e1 e2; omega
    · have : ¬ m = o.mint := fun e => hm e.symm
      simp only [hm, this, ite_false] at e1 e2; omega
  | donateRent src i a hs h =>
    obtain ⟨o, ho, -, -, rfl⟩ := donateRent_ok h
    have hi := (hinv.offers i o ho).1
    have e1 := tokTotal_setOffer W I (setSol s src (s.sol src - a)) i (some { o with rent := o.rent + a }) m
    rw [tokTotal_setSol] at e1
    simp only [setSol_offer, ho, vaultOf_some, hi, ite_true] at e1
    omega
  | donateFee src a hs h =>
    obtain ⟨-, -, rfl⟩ := donateFee_ok h
    rw [tokTotal_feeBox, tokTotal_setSol]
  | createTok w m' hw h =>
    obtain ⟨hb, rfl⟩ := createTok_ok h
    have e := tokTotal_setTok W I s w m' (some 0) m
    simp only [hb, Option.getD_none, Option.getD_some, ite_self] at e
    omega
  | closeTok w m' h =>
    obtain ⟨hb, rfl⟩ := closeTok_ok h
    have e := tokTotal_setTok W I s w m' none m
    simp only [hb, Option.getD_none, Option.getD_some, ite_self] at e
    omega
  | tick t h =>
    obtain ⟨-, rfl⟩ := tick_ok h
    rfl

theorem step_sol {s s' : State} (hinv : Inv W I s) (h : Step cfg W I s s') :
    solTotal W I s' = solTotal W I s := by
  cases h with
  | make seller i mint amount price rent expiry taker hw hi h =>
    obtain ⟨b, ho, -, -, -, -, -, hb, -, hr, -, rfl⟩ := make_ok h
    have e1 := solTotal_setOffer W I (setSol (setTok s seller mint (some (b - amount))) seller
      (s.sol seller - rent)) i
      (some { seller, mint, amount, price, sold := 0, vault := amount, rent, expiry, taker, paid := 0 })
    have e2 := solTotal_setSol W I (setTok s seller mint (some (b - amount))) seller (s.sol seller - rent)
    rw [solTotal_setTok] at e2
    simp only [setSol_offer, setTok_offer, setTok_sol, ho, rentOf_none, rentOf_some, hi, hw, ite_true] at e1 e2
    omega
  | take buyer i mint qty maxPay hw h =>
    obtain ⟨o, bt, ho, -, hne, -, -, -, -, -, hb, hpay, -, -, -, -, rfl⟩ := take_ok h
    have ⟨hi, hoi⟩ := hinv.offers i o ho
    rw [← Nat.add_right_cancel_iff (n := s.feeBox)]
    have e0 := solTotal_feeBox W I (setOffer (setTok (setSol (setSol s buyer (s.sol buyer - (cost o qty +
      fee cfg (cost o qty)))) o.seller (s.sol o.seller + cost o qty)) buyer o.mint (some (bt + qty))) i
      (some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + cost o qty }))
      (s.feeBox + fee cfg (cost o qty))
    have e1 := solTotal_setOffer W I (setTok (setSol (setSol s buyer (s.sol buyer - (cost o qty +
      fee cfg (cost o qty)))) o.seller (s.sol o.seller + cost o qty)) buyer o.mint (some (bt + qty))) i
      (some { o with sold := o.sold + qty, vault := o.vault - qty, paid := o.paid + cost o qty })
    have e2 := solTotal_setSol W I (setSol s buyer (s.sol buyer - (cost o qty + fee cfg (cost o qty))))
      o.seller (s.sol o.seller + cost o qty)
    have e3 := solTotal_setSol W I s buyer (s.sol buyer - (cost o qty + fee cfg (cost o qty)))
    rw [solTotal_setTok] at e1
    simp only [setOffer_feeBox, setTok_feeBox, setSol_feeBox, setSol_offer, setTok_offer, setSol_sol,
      ho, rentOf_some, hi, hw, hoi.seller_lt, ite_true, Ne.symm hne, ite_false] at e0 e1 e2 e3
    omega
  | cancel signer i h =>
    obtain ⟨o, b, ho, -, hb, -, -, rfl⟩ := cancel_ok h
    have ⟨hi, hoi⟩ := hinv.offers i o ho
    have e1 := solTotal_setOffer W I (setSol (setTok s o.seller o.mint (some (b + o.vault))) o.seller
      (s.sol o.seller + o.rent)) i none
    have e2 := solTotal_setSol W I (setTok s o.seller o.mint (some (b + o.vault))) o.seller (s.sol o.seller + o.rent)
    rw [solTotal_setTok] at e2
    simp only [setSol_offer, setTok_offer, setTok_sol, ho, rentOf_none, rentOf_some, hi, hoi.seller_lt,
      ite_true] at e1 e2
    omega
  | sweep a hf h =>
    obtain ⟨ha, -, rfl⟩ := sweep_ok h
    have e0 := solTotal_feeBox W I (setSol s cfg.feeWallet (s.sol cfg.feeWallet + a)) (s.feeBox - a)
    have e1 := solTotal_setSol W I s cfg.feeWallet (s.sol cfg.feeWallet + a)
    simp only [setSol_feeBox, hf, ite_true] at e0 e1
    omega
  | solTransfer src dst a hs hd h =>
    obtain ⟨hne, hle, -, -, rfl⟩ := solTransfer_ok h
    have e1 := solTotal_setSol W I (setSol s src (s.sol src - a)) dst (s.sol dst + a)
    have e2 := solTotal_setSol W I s src (s.sol src - a)
    simp only [setSol_sol, hs, hd, ite_true, Ne.symm hne, ite_false] at e1 e2
    omega
  | tokTransfer src dst m' a hs hd h =>
    obtain ⟨-, -, -, -, -, -, -, rfl⟩ := tokTransfer_ok h
    rfl
  | donateTok src i a hs h =>
    obtain ⟨o, bs, ho, -, -, -, rfl⟩ := donateTok_ok h
    have hi := (hinv.offers i o ho).1
    have e1 := solTotal_setOffer W I (setTok s src o.mint (some (bs - a))) i (some { o with vault := o.vault + a })
    rw [solTotal_setTok] at e1
    simp only [setTok_offer, ho, rentOf_some, hi, ite_true] at e1
    omega
  | donateRent src i a hs h =>
    obtain ⟨o, ho, hle, -, rfl⟩ := donateRent_ok h
    have hi := (hinv.offers i o ho).1
    have e1 := solTotal_setOffer W I (setSol s src (s.sol src - a)) i (some { o with rent := o.rent + a })
    have e2 := solTotal_setSol W I s src (s.sol src - a)
    simp only [setSol_offer, ho, rentOf_some, hi, hs, ite_true] at e1 e2
    omega
  | donateFee src a hs h =>
    obtain ⟨hle, -, rfl⟩ := donateFee_ok h
    have e0 := solTotal_feeBox W I (setSol s src (s.sol src - a)) (s.feeBox + a)
    have e1 := solTotal_setSol W I s src (s.sol src - a)
    simp only [setSol_feeBox, hs, ite_true] at e0 e1
    omega
  | createTok w m' hw h =>
    obtain ⟨-, rfl⟩ := createTok_ok h
    rfl
  | closeTok w m' h =>
    obtain ⟨-, rfl⟩ := closeTok_ok h
    rfl
  | tick t h =>
    obtain ⟨-, rfl⟩ := tick_ok h
    rfl

/-- The offers and rent parts of the invariant, with the supply part as `hsup`. -/
theorem step_inv_aux {s s' : State} (hinv : Inv W I s) (h : Step cfg W I s s')
    (hsup : ∀ m, tokTotal W I s' m < u64Limit) : Inv W I s' := by
  cases h with
  | make seller i mint amount price rent expiry taker hw hi h =>
    obtain ⟨b, ho, ha, hp, hal, hpl, hr, hb, hle, hrs, hrk, rfl⟩ := make_ok h
    refine ⟨?_, ?_, hsup⟩
    · intro i' o' ho'
      simp only [setOffer_offer, setSol_offer, setTok_offer] at ho'
      by_cases hii : i' = i
      · subst hii; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
        exact ⟨hi, ⟨hw, ha, hp, hal, hpl, Nat.zero_le _, by simp, hr, by simp⟩⟩
      · simp only [hii, ite_false] at ho'; exact hinv.offers i' o' ho'
    · intro w; simp only [setOffer_sol, setSol_sol, setTok_sol]
      split
      · exact hrk
      · exact hinv.rent w
  | take buyer i mint qty maxPay hw h =>
    obtain ⟨o, bt, ho, -, hne, -, -, hq, hqa, -, hb, hpay, hr1, hr2, hv, -, rfl⟩ := take_ok h
    have ⟨hi, hoi⟩ := hinv.offers i o ho
    refine ⟨?_, ?_, hsup⟩
    · intro i' o' ho'
      simp only [setFee_offer, setOffer_offer, setTok_offer, setSol_offer] at ho'
      by_cases hii : i' = i
      · subst hii; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
        have hc := cost_mul_ge o qty hoi.amount_pos
        have hf := hoi.paid_fair
        refine ⟨hi, ⟨hoi.seller_lt, hoi.amount_pos, hoi.price_pos, hoi.amount_lt, hoi.price_lt, ?_, ?_,
          hoi.rent_ge, ?_⟩⟩
        · (try simp only); omega
        · have := hoi.backed; (try simp only); omega
        · simp only [Nat.add_mul]; omega
      · simp only [hii, ite_false] at ho'; exact hinv.offers i' o' ho'
    · intro w; simp only [setFee_sol, setOffer_sol, setTok_sol, setSol_sol]
      split
      · exact hr2
      · split
        · exact hr1
        · exact hinv.rent w
  | cancel signer i h =>
    obtain ⟨o, b, ho, -, hb, -, hr, rfl⟩ := cancel_ok h
    refine ⟨?_, ?_, hsup⟩
    · intro i' o' ho'
      simp only [setOffer_offer, setSol_offer, setTok_offer] at ho'
      by_cases hii : i' = i
      · subst hii; simp at ho'
      · simp only [hii, ite_false] at ho'; exact hinv.offers i' o' ho'
    · intro w; simp only [setOffer_sol, setSol_sol, setTok_sol]
      split
      · exact hr
      · exact hinv.rent w
  | sweep a hf h =>
    obtain ⟨-, hr, rfl⟩ := sweep_ok h
    refine ⟨fun i o ho => hinv.offers i o ho, ?_, hsup⟩
    intro w; simp only [setFee_sol, setSol_sol]
    split
    · exact hr
    · exact hinv.rent w
  | solTransfer src dst a hs hd h =>
    obtain ⟨-, -, hr1, hr2, rfl⟩ := solTransfer_ok h
    refine ⟨fun i o ho => hinv.offers i o ho, ?_, hsup⟩
    intro w; simp only [setSol_sol]
    split
    · exact hr2
    · split
      · exact hr1
      · exact hinv.rent w
  | tokTransfer src dst m' a hs hd h =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := tokTransfer_ok h
    exact ⟨fun i o ho => hinv.offers i o ho, hinv.rent, hsup⟩
  | donateTok src i a hs h =>
    obtain ⟨o, bs, ho, -, -, -, rfl⟩ := donateTok_ok h
    refine ⟨?_, hinv.rent, hsup⟩
    intro i' o' ho'
    simp only [setOffer_offer, setTok_offer] at ho'
    by_cases hii : i' = i
    · subst hii; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
      have ⟨hi, hoi⟩ := hinv.offers i' o ho
      exact ⟨hi, ⟨hoi.seller_lt, hoi.amount_pos, hoi.price_pos, hoi.amount_lt, hoi.price_lt, hoi.sold_le,
        by have := hoi.backed; (try simp only); omega, hoi.rent_ge, hoi.paid_fair⟩⟩
    · simp only [hii, ite_false] at ho'; exact hinv.offers i' o' ho'
  | donateRent src i a hs h =>
    obtain ⟨o, ho, -, hr, rfl⟩ := donateRent_ok h
    refine ⟨?_, ?_, hsup⟩
    · intro i' o' ho'
      simp only [setOffer_offer, setSol_offer] at ho'
      by_cases hii : i' = i
      · subst hii; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
        have ⟨hi, hoi⟩ := hinv.offers i' o ho
        exact ⟨hi, ⟨hoi.seller_lt, hoi.amount_pos, hoi.price_pos, hoi.amount_lt, hoi.price_lt, hoi.sold_le,
          hoi.backed, by have := hoi.rent_ge; (try simp only); omega, hoi.paid_fair⟩⟩
      · simp only [hii, ite_false] at ho'; exact hinv.offers i' o' ho'
    · intro w; simp only [setOffer_sol, setSol_sol]
      split
      · exact hr
      · exact hinv.rent w
  | donateFee src a hs h =>
    obtain ⟨-, hr, rfl⟩ := donateFee_ok h
    refine ⟨fun i o ho => hinv.offers i o ho, ?_, hsup⟩
    intro w; simp only [setFee_sol, setSol_sol]
    split
    · exact hr
    · exact hinv.rent w
  | createTok w m' hw h =>
    obtain ⟨-, rfl⟩ := createTok_ok h
    exact ⟨fun i o ho => hinv.offers i o ho, hinv.rent, hsup⟩
  | closeTok w m' h =>
    obtain ⟨-, rfl⟩ := closeTok_ok h
    exact ⟨fun i o ho => hinv.offers i o ho, hinv.rent, hsup⟩
  | tick t h =>
    obtain ⟨-, rfl⟩ := tick_ok h
    exact ⟨fun i o ho => hinv.offers i o ho, hinv.rent, hsup⟩

theorem step_inv {s s' : State} (hinv : Inv W I s) (h : Step cfg W I s s') : Inv W I s' :=
  step_inv_aux hinv h (fun m => step_tok hinv h m ▸ hinv.supply m)

/-! ## Whole runs -/

theorem reachable_inv {s₀ s : State} (h₀ : Init W I s₀) (h : Reachable cfg W I s₀ s) : Inv W I s := by
  induction h with
  | init => exact h₀.inv
  | step _ hs ih => exact step_inv ih hs

/-- No run creates or destroys a token, of any mint. -/
theorem reachable_tok {s₀ s : State} (h₀ : Init W I s₀) (h : Reachable cfg W I s₀ s) (m : Mint) :
    tokTotal W I s m = tokTotal W I s₀ m := by
  induction h with
  | init => rfl
  | step hr hs ih => rw [step_tok (reachable_inv h₀ hr) hs m, ih]

/-- No run creates or destroys a lamport. -/
theorem reachable_sol {s₀ s : State} (h₀ : Init W I s₀) (h : Reachable cfg W I s₀ s) :
    solTotal W I s = solTotal W I s₀ := by
  induction h with
  | init => rfl
  | step hr hs ih => rw [step_sol (reachable_inv h₀ hr) hs, ih]

end

end Otc
