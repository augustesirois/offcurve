import Program
import Otc

/-!
# The program agrees with the model

`Program.lean` is what runs on chain: 64-bit numbers, account bytes, calls to the token and System programs.
`Otc/` is the model the promises are proven on, with unbounded numbers. This file proves the two meet where
the money is decided.

* `feeOf_agrees`: the program's fee is the model's `fee`, at the deployed rate.
* `quote_agrees`: when the program's price check `quote` passes, the model's checks pass on the same numbers,
  and what the seller gets is exactly the model's `cost`, rounded the same way, with no wrap-around. So any
  take the model refuses for its size or price, the program refuses too.

The calls to the token and System programs, and the compiled bytecode, are tested (see `litesvm/`), not
proven here.
-/

namespace Link

open LeanSVM Kit

/-- The model's settings for the deployed program. -/
def cfg (feeWallet : Otc.Wallet) : Otc.Config := ⟨Program.FEE_BPS.toNat, feeWallet, by decide⟩

theorem feeOf_agrees (w : Otc.Wallet) {c f : UInt64} {s s' : SvmState} (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : Program.feeOf c s = .ok f s') : f.toNat = Otc.fee (cfg w) c.toNat := by
  unfold Program.feeOf at h
  obtain ⟨-, hq, -, -⟩ := Kit.mulDiv64_ok n hsp h8 h
  rw [hq]; rfl

/-- If the program's price check passes for an offer whose numbers are `amount`, `price` and `sold`, the model's
checks on quantity and price pass too, and the program charges exactly the model's cost. (`quote` needs 16 bytes
of stack, for its two `mulDiv64`.) -/
theorem quote_agrees (w : Otc.Wallet) (o : Otc.Offer) {qty maxPay amount price sold c : UInt64} {s s' : SvmState}
    (hsp : 16 ≤ s.stackSp.toNat)
    (ha : o.amount = amount.toNat) (hp : o.price = price.toNat) (hs : o.sold = sold.toNat)
    (h : Program.quote qty maxPay amount price sold s = .ok c s') :
    0 < qty.toNat ∧ qty.toNat ≤ o.amount - o.sold ∧ c.toNat = Otc.cost o qty.toNat ∧
      c.toNat + Otc.fee (cfg w) c.toNat ≤ maxPay.toNat := by
  unfold Program.quote at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hq0, e1⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hq1, e2⟩ := require_ok h2
  obtain ⟨c', s3, h3, k3⟩ := bind_ok k2
  subst e1 e2
  unfold Program.costOf at h3
  obtain ⟨-, hc, hsp3⟩ := Kit.mulDiv64Ceil_ok 16 hsp (by decide) h3
  obtain ⟨f, s4, h4, k4⟩ := bind_ok k3
  have hf := feeOf_agrees w 8 (by omega) (by decide) h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hq2, -⟩ := require_ok h5
  obtain ⟨rfl, -⟩ := pure_ok k5
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_add, UInt64.toNat_zero] at hq0 hq1 hq2
  obtain ⟨hsa, hqs⟩ := hq1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsa)] at hqs
  have hcl := c'.toNat_lt
  have hfl := f.toNat_lt
  refine ⟨hq0, by rw [ha, hs]; exact hqs, by rw [hc, Otc.cost, ha, hp], ?_⟩
  rw [← hf]
  obtain ⟨hw, hm⟩ := hq2
  have : c'.toNat + f.toNat < 2 ^ 64 := by
    rcases Nat.lt_or_ge (c'.toNat + f.toNat) (2 ^ 64) with h | h
    · exact h
    · exfalso; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hw; omega
  rw [Nat.mod_eq_of_lt this] at hm
  exact hm

end Link

namespace Link

/-! ## Who may take, and until when

`make` stores a private offer as `priv = 1` with the taker's key, and an expiring one as `expires = 1` with the
expiry. Read that way, the program's checks are the model's. -/

/-- With `priv = 1` exactly when the offer names a taker, and `isTaker` the comparison of that taker's key with
the buyer's, the program's check is the model's `mayTake`. -/
theorem takerOk_agrees (taker : Option Otc.Wallet) (buyer : Otc.Wallet) (priv : UInt8) (isTaker : Bool)
    (henc : priv = 1 ↔ taker.isSome) (hk : ∀ t, taker = some t → (isTaker = true ↔ t = buyer)) :
    Program.takerOk priv isTaker = Otc.mayTake taker buyer := by
  unfold Program.takerOk Otc.mayTake
  cases taker with
  | none =>
    have : priv ≠ 1 := fun h => by simpa using henc.mp h
    rw [bne_iff_ne.mpr this]; rfl
  | some t =>
    have hp : priv = 1 := henc.mpr rfl
    have hkt := hk t rfl
    subst hp
    cases isTaker
    · have : t ≠ buyer := fun h => by simpa using hkt.mpr h
      simp [this]
    · simp [hkt.mp rfl]

/-- With `expires = 1` exactly when the offer has an expiry, stored as `expiry`, the program's check at clock time
`now` is the model's `live`. -/
theorem liveOk_agrees (e : Option Nat) (expires : UInt8) (now expiry : UInt64)
    (henc : expires = 1 ↔ e.isSome) (he : ∀ x, e = some x → x = expiry.toNat) :
    Program.liveOk expires now expiry = Otc.live e now.toNat := by
  unfold Program.liveOk Otc.live
  cases e with
  | none =>
    have : expires ≠ 1 := fun h => by simpa using henc.mp h
    rw [bne_iff_ne.mpr this]; rfl
  | some x =>
    have hp : expires = 1 := henc.mpr rfl
    rw [he x rfl]
    simp [hp, UInt64.lt_iff_toNat_lt]

end Link

namespace Link

open LeanSVM Kit

/-! ## `sweep`, the whole instruction

Fees leave the fee box only through `sweep`. Proven here about the program itself, not the model: whatever the
accounts passed, `sweep` either changes nothing or moves the fee box's balance above its rent, and only to the
fixed fee wallet. -/

/-- The program's key test is equality of the key at `p` with the four words. -/
theorem keyIs_eq (p : Ptr) (w0 w1 w2 w3 : UInt64) (s : SvmState) :
    Program.keyIs p w0 w1 w2 w3 s = .ok (decide (key s p = (w0, w1, w2, w3))) s := by
  unfold Program.keyIs key
  simp only [loadU64, bind_apply, rawLoadU64_apply, pure_apply, Prod.mk.injEq, UInt64.add_zero]
  by_cases h0 : s.readU64 p = w0 <;> by_cases h1 : s.readU64 (p + 8) = w1 <;>
    by_cases h2 : s.readU64 (p + 16) = w2 <;> by_cases h3 : s.readU64 (p + 24) = w3 <;> simp [h0, h1, h2, h3]

/-- Finding the next account reads memory and changes nothing. -/
theorem nextCursor_eq (acc : AccountView) (s : SvmState) : ∃ p, AccountView.nextCursor acc s = .ok p s := by
  unfold AccountView.nextCursor
  simp only [bind_apply, rawLoadU8_apply]
  split <;> exact ⟨_, rfl⟩

/-- If `sweep` succeeds, the first account is the fee box (its fixed address, owned by this program), the second
is the fixed fee wallet, and either nothing changed or the fee box's balance above its rent moved to the fee
wallet and nothing else. -/
theorem sweep_ok {a0 progId : Ptr} {s s' : SvmState} {u : Unit} (h : Program.sweep a0 progId s = .ok u s') :
    ∃ w : AccountView,
      key s (AccountView.keyPtr a0) = (Program.FEE_BOX0, Program.FEE_BOX1, Program.FEE_BOX2, Program.FEE_BOX3) ∧
      key s (AccountView.ownerPtr a0) = key s progId ∧
      key s (AccountView.keyPtr w) = (Program.FEE_WALLET0, Program.FEE_WALLET1, Program.FEE_WALLET2, Program.FEE_WALLET3) ∧
      (s' = s ∨ (Program.RENT_MIN < bal s a0 ∧ moveLamports a0 w (bal s a0 - Program.RENT_MIN) s = .ok () s')) := by
  unfold Program.sweep Program.next at h
  obtain ⟨w, hw⟩ := nextCursor_eq a0 s
  simp only [bind_apply, hw, rawLoadU8_apply, rawLoadU64_apply, pure_apply, require_apply, keyIs_eq, pubkeyEq_eq,
    AccountView.requireNonDup, AccountView.dataLen, AccountView.isWritable, AccountView.lamports] at h
  refine ⟨w, ?_⟩
  by_cases c1 : (s.readU8 w == ABI.nonDupMarker) = true
  case neg => simp [c1] at h
  simp only [c1, ite_true] at h
  by_cases c2 : key s (AccountView.keyPtr a0) = (Program.FEE_BOX0, Program.FEE_BOX1, Program.FEE_BOX2, Program.FEE_BOX3)
  case neg => simp [c2] at h
  simp only [c2, decide_true, ite_true] at h
  by_cases c3 : key s (AccountView.ownerPtr a0) = key s progId
  case neg => simp [c3] at h
  simp only [c3, decide_true, ite_true] at h
  by_cases c4 : (s.readU64 (a0 + ABI.accDataLenOffset) == 0) = true
  case neg => simp [c4] at h
  simp only [c4, ite_true] at h
  by_cases c5 : (s.readU8 (a0 + ABI.accIsWritableOffset) != 0) = true
  case neg => simp [c5] at h
  simp only [c5, ite_true] at h
  by_cases c6 : key s (AccountView.keyPtr w) =
      (Program.FEE_WALLET0, Program.FEE_WALLET1, Program.FEE_WALLET2, Program.FEE_WALLET3)
  case neg => simp [c6] at h
  simp only [c6, decide_true, ite_true] at h
  refine ⟨c2, c3, c6, ?_⟩
  by_cases c7 : s.readU64 (a0 + ABI.accLamportsOffset) > Program.RENT_MIN
  · simp only [c7, ite_true] at h
    exact Or.inr ⟨c7, h⟩
  · simp only [c7, ite_false, pure_apply, SvmStep.ok.injEq] at h
    exact Or.inl h.2.symm

/-- The same, as balances: when `sweep` moves lamports, the fee box keeps exactly its rent, the fee wallet gains
the rest, and no other byte of memory changes. (`hap`: the two balances are different 8-byte fields, true of any
two accounts the runtime passes, since `sweep` refuses a repeated account.) -/
theorem sweep_moves {a0 progId : Ptr} {s s' : SvmState} {u : Unit} (h : Program.sweep a0 progId s = .ok u s') :
    ∃ w : AccountView,
      key s (AccountView.keyPtr w) = (Program.FEE_WALLET0, Program.FEE_WALLET1, Program.FEE_WALLET2, Program.FEE_WALLET3) ∧
      (s' = s ∨
        (Apart (a0 + ABI.accLamportsOffset) (w + ABI.accLamportsOffset) →
          (bal s' a0).toNat = Program.RENT_MIN.toNat ∧
          (bal s' w).toNat = (bal s w).toNat + ((bal s a0).toNat - Program.RENT_MIN.toNat) ∧
          ∀ x, Outside x (a0 + ABI.accLamportsOffset) → Outside x (w + ABI.accLamportsOffset) →
            s'.mem x = s.mem x)) := by
  obtain ⟨w, -, -, hk, hs⟩ := sweep_ok h
  refine ⟨w, hk, ?_⟩
  rcases hs with hs | ⟨hlt, hm⟩
  · exact Or.inl hs
  · refine Or.inr fun hap => ?_
    obtain ⟨h1, -, h2, -, h3, -⟩ := moveLamports_ok hap hm
    have hle : Program.RENT_MIN ≤ bal s a0 := UInt64.le_of_lt hlt
    rw [UInt64.toNat_sub_of_le _ _ hle] at h1 h2
    have := UInt64.le_iff_toNat_le.mp hle
    refine ⟨by omega, h2, h3⟩

end Link
