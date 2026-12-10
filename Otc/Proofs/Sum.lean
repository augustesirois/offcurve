import Otc.Model

/-! # Finite sums and the two totals under updates -/

namespace Otc

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ x, x < n → f x = g x) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun x hx => h x (by omega)), h n (by omega)]

/-- Changing one term of a sum. -/
theorem sumTo_set (n k : Nat) (f : Nat → Nat) (v : Nat) :
    sumTo n (fun x => if x = k then v else f x) + (if k < n then f k else 0) =
      sumTo n f + (if k < n then v else 0) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    by_cases hk : k < n
    · have : k < n + 1 := by omega
      simp only [hk, ite_true, this] at ih ⊢
      have hn : n ≠ k := by omega
      simp only [hn, ite_false]
      omega
    · by_cases hkn : k = n
      · subst hkn
        simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, Nat.add_zero] at ih ⊢
        omega
      · have : ¬ k < n + 1 := by omega
        have hn : n ≠ k := fun e => hkn e.symm
        simp only [hk, this, ite_false, hn, Nat.add_zero] at ih ⊢
        omega

theorem le_sumTo {n k : Nat} {f : Nat → Nat} (hk : k < n) : f k ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h : k < n
    · have := ih h; omega
    · have : k = n := by omega
      subst this; omega

theorem two_le_sumTo {n a b : Nat} {f : Nat → Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    f a + f b ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h1 : a < n
    · by_cases h2 : b < n
      · have := ih h1 h2; omega
      · have : b = n := by omega
        subst this; have := le_sumTo (f := f) h1; omega
    · have : a = n := by omega
      subst this
      have := le_sumTo (f := f) (show b < a by omega); omega

/-! ## Updates -/

@[simp] theorem setTok_tok (s : State) (w : Wallet) (m : Mint) (v : Option Nat) (w' : Wallet) (m' : Mint) :
    (setTok s w m v).tok w' m' = if w' = w ∧ m' = m then v else s.tok w' m' := rfl
@[simp] theorem setTok_sol (s : State) (w : Wallet) (m : Mint) (v : Option Nat) :
    (setTok s w m v).sol = s.sol := rfl
@[simp] theorem setTok_offer (s : State) (w : Wallet) (m : Mint) (v : Option Nat) :
    (setTok s w m v).offer = s.offer := rfl
@[simp] theorem setTok_feeBox (s : State) (w : Wallet) (m : Mint) (v : Option Nat) :
    (setTok s w m v).feeBox = s.feeBox := rfl
@[simp] theorem setTok_now (s : State) (w : Wallet) (m : Mint) (v : Option Nat) :
    (setTok s w m v).now = s.now := rfl

@[simp] theorem setSol_sol (s : State) (w : Wallet) (v : Nat) (w' : Wallet) :
    (setSol s w v).sol w' = if w' = w then v else s.sol w' := rfl
@[simp] theorem setSol_tok (s : State) (w : Wallet) (v : Nat) : (setSol s w v).tok = s.tok := rfl
@[simp] theorem setSol_offer (s : State) (w : Wallet) (v : Nat) : (setSol s w v).offer = s.offer := rfl
@[simp] theorem setSol_feeBox (s : State) (w : Wallet) (v : Nat) : (setSol s w v).feeBox = s.feeBox := rfl
@[simp] theorem setSol_now (s : State) (w : Wallet) (v : Nat) : (setSol s w v).now = s.now := rfl

@[simp] theorem setOffer_offer (s : State) (i : Nat) (o : Option Offer) (i' : Nat) :
    (setOffer s i o).offer i' = if i' = i then o else s.offer i' := rfl
@[simp] theorem setOffer_tok (s : State) (i : Nat) (o : Option Offer) : (setOffer s i o).tok = s.tok := rfl
@[simp] theorem setOffer_sol (s : State) (i : Nat) (o : Option Offer) : (setOffer s i o).sol = s.sol := rfl
@[simp] theorem setOffer_feeBox (s : State) (i : Nat) (o : Option Offer) :
    (setOffer s i o).feeBox = s.feeBox := rfl
@[simp] theorem setOffer_now (s : State) (i : Nat) (o : Option Offer) : (setOffer s i o).now = s.now := rfl

@[simp] theorem setFee_tok (s : State) (f : Nat) : (setFee s f).tok = s.tok := rfl
@[simp] theorem setFee_sol (s : State) (f : Nat) : (setFee s f).sol = s.sol := rfl
@[simp] theorem setFee_offer (s : State) (f : Nat) : (setFee s f).offer = s.offer := rfl
@[simp] theorem setFee_feeBox (s : State) (f : Nat) : (setFee s f).feeBox = f := rfl
@[simp] theorem setFee_now (s : State) (f : Nat) : (setFee s f).now = s.now := rfl
@[simp] theorem setNow_tok (s : State) (t : Nat) : (setNow s t).tok = s.tok := rfl
@[simp] theorem setNow_sol (s : State) (t : Nat) : (setNow s t).sol = s.sol := rfl
@[simp] theorem setNow_offer (s : State) (t : Nat) : (setNow s t).offer = s.offer := rfl
@[simp] theorem setNow_feeBox (s : State) (t : Nat) : (setNow s t).feeBox = s.feeBox := rfl
@[simp] theorem setNow_now (s : State) (t : Nat) : (setNow s t).now = t := rfl

@[simp] theorem vaultOf_none (m : Mint) : vaultOf none m = 0 := rfl
@[simp] theorem vaultOf_some (o : Offer) (m : Mint) : vaultOf (some o) m = if o.mint = m then o.vault else 0 := rfl
@[simp] theorem rentOf_none : rentOf none = 0 := rfl
@[simp] theorem rentOf_some (o : Offer) : rentOf (some o) = o.rent := rfl

/-! ## The totals under each update -/

theorem tokTotal_setTok (W I : Nat) (s : State) (w : Wallet) (m : Mint) (v : Option Nat) (m' : Mint) :
    tokTotal W I (setTok s w m v) m' + (if m' = m ∧ w < W then (s.tok w m).getD 0 else 0) =
      tokTotal W I s m' + (if m' = m ∧ w < W then v.getD 0 else 0) := by
  unfold tokTotal
  simp only [setTok_offer]
  by_cases hm : m' = m
  · subst hm
    have e : (fun x => ((setTok s w m' v).tok x m').getD 0) =
        (fun x => if x = w then v.getD 0 else (s.tok x m').getD 0) := by
      funext x; by_cases hx : x = w <;> simp [hx]
    rw [e]
    have := sumTo_set W w (fun x => (s.tok x m').getD 0) (v.getD 0)
    generalize (sumTo W fun x => if x = w then v.getD 0 else (s.tok x m').getD 0) = A at this ⊢
    by_cases hw : w < W <;> simp only [hw, and_self, and_false, ite_true, ite_false] at this ⊢ <;> omega
  · have e : (fun x => ((setTok s w m v).tok x m').getD 0) = (fun x => (s.tok x m').getD 0) := by
      funext x; simp [hm]
    simp [hm]

theorem tokTotal_setSol (W I : Nat) (s : State) (w : Wallet) (v : Nat) (m : Mint) :
    tokTotal W I (setSol s w v) m = tokTotal W I s m := rfl

theorem tokTotal_setOffer (W I : Nat) (s : State) (i : Nat) (o : Option Offer) (m : Mint) :
    tokTotal W I (setOffer s i o) m + (if i < I then vaultOf (s.offer i) m else 0) =
      tokTotal W I s m + (if i < I then vaultOf o m else 0) := by
  unfold tokTotal
  simp only [setOffer_tok, setOffer_offer]
  have := sumTo_set I i (fun x => vaultOf (s.offer x) m) (vaultOf o m)
  have e : (fun x => vaultOf (if x = i then o else s.offer x) m) =
      (fun x => if x = i then vaultOf o m else vaultOf (s.offer x) m) := by
    funext x; by_cases hx : x = i <;> simp [hx]
  rw [e]
  generalize (sumTo I fun x => if x = i then vaultOf o m else vaultOf (s.offer x) m) = A at this ⊢
  by_cases hi : i < I <;> simp only [hi, ite_true, ite_false] at this ⊢ <;> omega

theorem solTotal_setSol (W I : Nat) (s : State) (w : Wallet) (v : Nat) :
    solTotal W I (setSol s w v) + (if w < W then s.sol w else 0) =
      solTotal W I s + (if w < W then v else 0) := by
  unfold solTotal
  simp only [setSol_offer, setSol_feeBox]
  have := sumTo_set W w s.sol v
  have e : (setSol s w v).sol = (fun x => if x = w then v else s.sol x) := by
    funext x; simp
  rw [e]
  generalize (sumTo W fun x => if x = w then v else s.sol x) = A at this ⊢
  by_cases hw : w < W <;> simp only [hw, ite_true, ite_false] at this ⊢ <;> omega

theorem solTotal_setTok (W I : Nat) (s : State) (w : Wallet) (m : Mint) (v : Option Nat) :
    solTotal W I (setTok s w m v) = solTotal W I s := rfl

theorem solTotal_setOffer (W I : Nat) (s : State) (i : Nat) (o : Option Offer) :
    solTotal W I (setOffer s i o) + (if i < I then rentOf (s.offer i) else 0) =
      solTotal W I s + (if i < I then rentOf o else 0) := by
  unfold solTotal
  simp only [setOffer_sol, setOffer_feeBox, setOffer_offer]
  have := sumTo_set I i (fun x => rentOf (s.offer x)) (rentOf o)
  have e : (fun x => rentOf (if x = i then o else s.offer x)) =
      (fun x => if x = i then rentOf o else rentOf (s.offer x)) := by
    funext x; by_cases hx : x = i <;> simp [hx]
  rw [e]
  generalize (sumTo I fun x => if x = i then rentOf o else rentOf (s.offer x)) = A at this ⊢
  by_cases hi : i < I <;> simp only [hi, ite_true, ite_false] at this ⊢ <;> omega

theorem ata_le_tokTotal {W I : Nat} {s : State} {w : Wallet} {m : Mint} {b : Nat} (hw : w < W)
    (h : s.tok w m = some b) : b ≤ tokTotal W I s m := by
  unfold tokTotal
  have := le_sumTo (f := fun x => (s.tok x m).getD 0) hw
  simp only [h, Option.getD_some] at this; omega

theorem ata_vault_le_tokTotal {W I : Nat} {s : State} {w : Wallet} {i : Nat} {o : Offer} {b : Nat}
    (hw : w < W) (hi : i < I) (h : s.tok w o.mint = some b) (ho : s.offer i = some o) :
    b + o.vault ≤ tokTotal W I s o.mint := by
  unfold tokTotal
  have h1 := le_sumTo (f := fun x => (s.tok x o.mint).getD 0) hw
  have h2 := le_sumTo (f := fun x => vaultOf (s.offer x) o.mint) hi
  simp only [h, Option.getD_some, ho, vaultOf_some, ite_true] at h1 h2; omega

theorem two_atas_le_tokTotal {W I : Nat} {s : State} {w w' : Wallet} {m : Mint} {b b' : Nat}
    (hw : w < W) (hw' : w' < W) (hne : w ≠ w') (h : s.tok w m = some b) (h' : s.tok w' m = some b') :
    b + b' ≤ tokTotal W I s m := by
  unfold tokTotal
  have := two_le_sumTo (f := fun x => (s.tok x m).getD 0) hw hw' hne
  simp only [h, h', Option.getD_some] at this; omega

end Otc
