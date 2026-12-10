import Link.Basic

/-!
# Tools for proofs about whole instructions

* Rewrite rules that turn a run of reads and checks into the list of conditions it checked
  (`require_bind`, `rawLoadU8_bind`, ...), used with `simp only`.
* `Tame`: a computation that leaves the call handler alone (everything here but calls to other programs).
* `Kept s s' lo`: from `s` to `s'` only the stack between `lo` and `s`'s stack pointer changed, and the stack
  pointer stayed in that range.
* The stack-using steps of `take`'s checks: the clock (`nowUnix_ok`), the price check (`quote_ok`) and the
  fee (`feeOf_ok`).
-/

namespace Link

open LeanSVM LeanSVM.CPI Kit

/-! ## Rewrite rules -/

theorem require_bind {β : Type} (c : Bool) (e : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (SolanaM.require c e >>= f) s = if c = true then f () s else .err e s := by
  cases c <;> rfl

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (m1 m2 : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    ((if c then m1 else m2) >>= f) s = if c then (m1 >>= f) s else (m2 >>= f) s := by
  by_cases h : c <;> simp [h]

theorem ite_err_eq_ok {α : Type} {c : Prop} [Decidable c] {a : SvmStep α} {e : UInt64} {t s' : SvmState} {u : α} :
    ((if c then a else .err e t) = .ok u s') ↔ c ∧ a = .ok u s' := by
  by_cases h : c <;> simp [h]

theorem pubkeyEq_bind {β : Type} (p q : Ptr) (f : Bool → SolanaM β) (s : SvmState) :
    (pubkeyEq p q >>= f) s = f (decide (key s p = key s q)) s := by
  simp [pubkeyEq_eq]

theorem keyIs_bind {β : Type} (p : Ptr) (w0 w1 w2 w3 : UInt64) (f : Bool → SolanaM β) (s : SvmState) :
    (Program.keyIs p w0 w1 w2 w3 >>= f) s = f (decide (key s p = (w0, w1, w2, w3))) s := by
  simp [keyIs_eq]

theorem rawLoadU8_bind {β : Type} (p : Ptr) (f : UInt8 → SolanaM β) (s : SvmState) :
    (rawLoadU8 p >>= f) s = f (s.readU8 p) s := rfl

theorem rawLoadU64_bind {β : Type} (p : Ptr) (f : UInt64 → SolanaM β) (s : SvmState) :
    (rawLoadU64 p >>= f) s = f (s.readU64 p) s := rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → SolanaM β) (s : SvmState) :
    ((pure a : SolanaM α) >>= f) s = f a s := rfl

theorem fail_bind {α β : Type} (e : UInt64) (f : α → SolanaM β) (s : SvmState) :
    ((SolanaM.fail e : SolanaM α) >>= f) s = .err e s := rfl

theorem checkSystemProg_bind {β : Type} (sp : AccountView) (f : Unit → SolanaM β) (s : SvmState) :
    (checkSystemProg sp >>= f) s =
      if key s (sp + 8) = (0, 0, 0, 0) then f () s else .err Err.incorrectProgramId s := by
  unfold checkSystemProg key loadU64 AccountView.keyPtr
  simp only [bind_assoc', rawLoadU64_bind, require_bind, ABI.accKeyOffset, UInt64.add_zero, UInt64.add_assoc,
    UInt64.reduceAdd, beq_iff_eq, UInt64.or_eq_zero_iff, Prod.mk.injEq, and_assoc]

/-! ## Computations that leave the call handler alone -/

structure Tame {α : Type} (m : SolanaM α) : Prop where
  run : ∀ s a s', m s = .ok a s' → s'.cpiHandler = s.cpiHandler

theorem Tame.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : Tame m) (hf : ∀ a, Tame (f a)) :
    Tame (m >>= f) := by
  constructor
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  rw [(hf a).run s1 b s' h2, hm.run s a s1 h1]

theorem tame_pure {α : Type} (a : α) : Tame (pure a : SolanaM α) := ⟨by intro s b s' h; cases h; rfl⟩
theorem tame_require (c : Bool) (e : UInt64) : Tame (SolanaM.require c e) :=
  ⟨by intro s b s' h; exact (require_ok h).2 ▸ rfl⟩
theorem tame_fail {α : Type} (e : UInt64) : Tame (SolanaM.fail e : SolanaM α) := ⟨by intro s b s' h; cases h⟩
theorem tame_ite {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} (h1 : Tame m1) (h2 : Tame m2) :
    Tame (if c then m1 else m2) := by
  by_cases hc : c <;> simp [hc] <;> assumption
theorem tame_rawLoadU64 (p : Ptr) : Tame (rawLoadU64 p) := ⟨by intro s b s' h; cases h; rfl⟩
theorem tame_rawStoreU64 (p v : UInt64) : Tame (rawStoreU64 p v) := ⟨by intro s b s' h; cases h; rfl⟩
theorem tame_rawStackAlloc (n : UInt64) : Tame (rawStackAlloc n) := ⟨by intro s b s' h; cases h; rfl⟩

macro "tame" : tactic => `(tactic| repeat' (first
  | exact tame_pure _
  | exact tame_require _ _
  | exact tame_fail _
  | exact tame_rawLoadU64 _
  | exact tame_rawStoreU64 _ _
  | exact tame_rawStackAlloc _
  | intro _
  | with_reducible apply tame_ite
  | with_reducible apply Tame.bind))

theorem tame_slow (a b d o : UInt64) : Tame (MD.mulDiv128Slow a b d o) := by
  unfold MD.mulDiv128Slow; tame

theorem tame_mulDiv64 (a b d : UInt64) : Tame (LeanSVM.Math.mulDiv64 a b d) := by
  rw [MD.slow_eq]; unfold MD.mulDiv64 stackAlloc; tame; exact tame_slow _ _ _ _

theorem tame_mulDiv64Ceil (a b d : UInt64) : Tame (LeanSVM.Math.mulDiv64Ceil a b d) := by
  rw [MD.ceil_eq]; unfold MD.mulDiv64Ceil checkedAdd64; tame; rw [← MD.slow_eq]; exact tame_mulDiv64 _ _ _

/-! ## Stack frames -/

/-- From `s` to `s'` only bytes in `[lo, sp)` changed (`sp` is `s`'s stack pointer), the stack pointer stayed in
`[lo, sp]`, and the call handler is the same. -/
def Kept (s s' : SvmState) (lo : Nat) : Prop :=
  s'.cpiHandler = s.cpiHandler ∧ lo ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ x : UInt64, x.toNat < lo ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x

theorem Kept.refl (s : SvmState) : Kept s s s.stackSp.toNat := ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem Kept.trans {s s1 s2 : SvmState} {a b : Nat} (h1 : Kept s s1 a) (h2 : Kept s1 s2 b) :
    Kept s s2 (min a b) := by
  obtain ⟨c1, l1, u1, m1⟩ := h1
  obtain ⟨c2, l2, u2, m2⟩ := h2
  refine ⟨c2.trans c1, by omega, by omega, fun x hx => ?_⟩
  rw [m2 x (by omega), m1 x (by omega)]

theorem Kept.mono {s s' : SvmState} {a b : Nat} (h : Kept s s' a) (hb : b ≤ a) : Kept s s' b := by
  obtain ⟨c, l, u, m⟩ := h
  exact ⟨c, by omega, u, fun x hx => m x (by omega)⟩

/-- A word above the old stack pointer reads the same. -/
theorem Kept.read {s s' : SvmState} {lo : Nat} (h : Kept s s' lo) {a : UInt64}
    (ha : s.stackSp.toNat ≤ a.toNat) (ha' : a.toNat + 8 < 2 ^ 64) : s'.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => h.2.2.2 _ (Or.inr (by
    have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega))

theorem Kept.byte {s s' : SvmState} {lo : Nat} (h : Kept s s' lo) {a : UInt64}
    (ha : s.stackSp.toNat ≤ a.toNat) : s'.mem a = s.mem a := h.2.2.2 _ (Or.inr ha)

theorem Kept.key {s s' : SvmState} {lo : Nat} (h : Kept s s' lo) {a : UInt64}
    (ha : s.stackSp.toNat ≤ a.toNat) (ha' : a.toNat + 32 < 2 ^ 64) : key s' a = key s a := by
  unfold Kit.key
  have e8 : (a + 8).toNat = a.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  have e16 : (a + 16).toNat = a.toNat + 16 := by rw [UInt64.toNat_add]; simp; omega
  have e24 : (a + 24).toNat = a.toNat + 24 := by rw [UInt64.toNat_add]; simp; omega
  rw [h.read ha (by omega), h.read (a := a + 8) (by omega) (by omega), h.read (a := a + 16) (by omega) (by omega),
    h.read (a := a + 24) (by omega) (by omega)]

theorem mulDiv_kept {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (hst : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8)
    (hm : ∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x)
    (hc : s'.cpiHandler = s.cpiHandler) : Kept s s' (s.stackSp.toNat - 8) := by
  have e : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  refine ⟨hc, ?_, ?_, fun x hx => hm x ?_⟩
  · rcases hst with h | h <;> rw [h] <;> omega
  · rcases hst with h | h <;> rw [h] <;> omega
  · rcases hx with hx | hx
    · left; rw [UInt64.lt_iff_toNat_lt, e]; exact hx
    · right; rw [UInt64.le_iff_toNat_le]; exact hx

/-! ## The stack-using steps -/

/-- The fee: the model's formula, 8 bytes of stack. -/
theorem feeOf_ok {c f : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : Program.feeOf c s = .ok f s') :
    f.toNat = c.toNat * 50 / 10000 ∧ Kept s s' (s.stackSp.toNat - 8) := by
  unfold Program.feeOf at h
  rw [MD.slow_eq] at h
  obtain ⟨-, hq, hst, hm⟩ := MD.mulDiv64_ok_spec _ _ _ _ s s' hsp h
  rw [← MD.slow_eq] at h
  exact ⟨by rw [hq]; rfl, mulDiv_kept hsp hst hm ((tame_mulDiv64 _ _ _).run s _ s' h)⟩

/-- The price check, in numbers, with the 16 bytes of stack it may use. -/
theorem quote_ok {qty maxPay amount price sold c : UInt64} {s s' : SvmState} (hsp : 16 ≤ s.stackSp.toNat)
    (h : Program.quote qty maxPay amount price sold s = .ok c s') :
    0 < qty.toNat ∧ sold.toNat ≤ amount.toNat ∧ qty.toNat ≤ amount.toNat - sold.toNat ∧
    c.toNat = (qty.toNat * price.toNat + amount.toNat - 1) / amount.toNat ∧
    c.toNat + c.toNat * 50 / 10000 ≤ maxPay.toNat ∧
    Kept s s' (s.stackSp.toNat - 16) := by
  unfold Program.quote at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hq0, e1⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hq1, e2⟩ := require_ok h2
  obtain ⟨c', s3, h3, k3⟩ := bind_ok k2
  subst e1 e2
  unfold Program.costOf at h3
  rw [MD.ceil_eq] at h3
  obtain ⟨-, hc, hst3, hm3⟩ := MD.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) h3
  rw [← MD.ceil_eq] at h3
  have K3 := mulDiv_kept (by omega) hst3 hm3 ((tame_mulDiv64Ceil _ _ _).run _ _ _ h3)
  obtain ⟨f, s4, h4, k4⟩ := bind_ok k3
  have ⟨hf, K4⟩ := feeOf_ok (by obtain ⟨_, l, _, _⟩ := K3; omega) h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hq2, e5⟩ := require_ok h5
  obtain ⟨rfl, e6⟩ := pure_ok k5
  subst e5 e6
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_add, UInt64.toNat_zero] at hq0 hq1 hq2
  obtain ⟨hsa, hqs⟩ := hq1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsa)] at hqs
  have hcl := c'.toNat_lt
  have hfl := f.toNat_lt
  obtain ⟨hw, hm⟩ := hq2
  have hno : c'.toNat + f.toNat < 2 ^ 64 := by
    rcases Nat.lt_or_ge (c'.toNat + f.toNat) (2 ^ 64) with h | h
    · exact h
    · exfalso; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hw; omega
  rw [Nat.mod_eq_of_lt hno] at hm
  have K := K3.trans K4
  refine ⟨hq0, hsa, hqs, hc, by rw [← hf]; exact hm, K.mono ?_⟩
  obtain ⟨_, l3, _, _⟩ := K3
  omega

/-- The clock: the unix time, with 40 bytes of stack. -/
theorem nowUnix_ok {v : UInt64} {s s' : SvmState} (hsp : 48 ≤ s.stackSp.toNat)
    (h : Program.nowUnix s = .ok v s') :
    v = s.unixTimestamp ∧ Kept s s' (s.stackSp.toNat - 40) := by
  have e40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  unfold Program.nowUnix stackAlloc getClock loadU64 at h
  obtain ⟨b, s1, h1, k1⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rc, s2, h2, k2⟩ := bind_ok k1
  unfold sysGetClock at h2
  have hb0 : (s.stackSp - 40 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, e40]; simp; omega
  simp only [hb0, Bool.false_eq_true, ite_false, SvmStep.ok.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨-, e3⟩ := require_ok h3
  subst e3
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at k3
  obtain ⟨rfl, rfl⟩ := k3
  have hlo : (s.stackSp - 40).toNat + 40 = s.stackSp.toNat := by omega
  refine ⟨?_, rfl, by simp; omega, by simp; omega, fun x hx => ?_⟩
  · simp only [readU64_writeU64_same]
  · have hw : ∀ (t : SvmState) (k v : UInt64), k.toNat ≤ 32 →
        (t.writeU64 (s.stackSp - 40 + k) v).mem x = t.mem x := by
      intro t k v hk
      have ek : (s.stackSp - 40 + k).toNat = s.stackSp.toNat - 40 + k.toNat := by
        rw [UInt64.toNat_add, e40]; have := s.stackSp.toNat_lt; omega
      apply mem_writeU64_outside
      · rw [UInt64.le_iff_toNat_le, ek]; have := s.stackSp.toNat_lt; simp; omega
      · rcases hx with hx | hx
        · left; rw [UInt64.lt_iff_toNat_lt, ek]; omega
        · right; rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, ek]; have := s.stackSp.toNat_lt; simp; omega
    have h0 := hw ({ s with stackSp := s.stackSp - 40 }) 0 s.slot (by decide)
    rw [UInt64.add_zero] at h0
    rw [hw _ 32 _ (by decide), hw _ 24 _ (by decide), hw _ 16 _ (by decide), hw _ 8 _ (by decide)]
    exact h0

end Link

namespace Link

open LeanSVM LeanSVM.CPI Kit

/-! ## Changes to named fields -/

/-- From `s` to `t`: the call handler is the same, the stack pointer went down to no lower than `lo`, and the only
bytes that changed are in `[lo, sp)` or in one of the 8-byte fields `fs`. -/
def Changed (s t : SvmState) (lo : Nat) (fs : List UInt64) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ lo ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ x : UInt64, (x.toNat < lo ∨ s.stackSp.toNat ≤ x.toNat) → (∀ a ∈ fs, Outside x a) → t.mem x = s.mem x

theorem Kept.changed {s t : SvmState} {lo : Nat} (h : Kept s t lo) : Changed s t lo [] :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx _ => h.2.2.2 x hx⟩

theorem Changed.trans {s t u : SvmState} {a b : Nat} {fs gs : List UInt64} (h1 : Changed s t a fs)
    (h2 : Changed t u b gs) : Changed s u (min a b) (fs ++ gs) := by
  obtain ⟨c1, l1, u1, m1⟩ := h1
  obtain ⟨c2, l2, u2, m2⟩ := h2
  refine ⟨c2.trans c1, by omega, by omega, fun x hx ho => ?_⟩
  rw [m2 x (by omega) (fun a ha => ho a (List.mem_append_right _ ha)),
    m1 x (by omega) (fun a ha => ho a (List.mem_append_left _ ha))]

theorem Changed.mono {s t : SvmState} {a b : Nat} {fs : List UInt64} (h : Changed s t a fs) (hb : b ≤ a) :
    Changed s t b fs := by
  obtain ⟨c, l, u, m⟩ := h
  exact ⟨c, by omega, u, fun x hx ho => m x (by omega) ho⟩

/-- Two 8-byte fields at least 8 apart (as numbers), neither wrapping. -/
def Far (r a : UInt64) : Prop := (r.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ r.toNat) ∧ r.toNat + 8 < 2 ^ 64 ∧
  a.toNat + 8 < 2 ^ 64

theorem Far.outside {r a : UInt64} (h : Far r a) {k : UInt64} (hk : k < 8) : Outside (r + k) a := by
  obtain ⟨h1, h2, h3⟩ := h
  have := UInt64.lt_iff_toNat_lt.mp hk
  unfold Outside
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add] at this ⊢
  simp at this ⊢
  omega

theorem Far.apart {r a : UInt64} (h : Far r a) : Apart r a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega
  · simp only [UInt64.le_iff_toNat_le]; simp; omega
  · simp only [UInt64.le_iff_toNat_le]; simp; omega

/-- A word above the old stack pointer, far from every changed field, reads the same. -/
theorem Changed.read {s t : SvmState} {lo : Nat} {fs : List UInt64} (h : Changed s t lo fs) {r : UInt64}
    (hr : s.stackSp.toNat ≤ r.toNat) (hr' : r.toNat + 8 < 2 ^ 64) (hf : ∀ a ∈ fs, Far r a) :
    t.readU64 r = s.readU64 r :=
  readU64_congr fun k hk => h.2.2.2 _ (Or.inr (by
    have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega))
    (fun a ha => (hf a ha).outside hk)

theorem Changed.byte {s t : SvmState} {lo : Nat} {fs : List UInt64} (h : Changed s t lo fs) {r : UInt64}
    (hr : s.stackSp.toNat ≤ r.toNat) (hr' : r.toNat + 8 < 2 ^ 64) (hf : ∀ a ∈ fs, Far r a) :
    t.mem r = s.mem r := by
  have := h.2.2.2 r (Or.inr hr) (fun a ha => by have := (hf a ha).outside (k := 0) (by decide); simpa using this)
  exact this

end Link

namespace Link

open LeanSVM Kit

/-- Every field in `fs` is far from the 8 bytes at `r`. Proven by arithmetic on the addresses. -/
macro "far" : tactic => `(tactic| ((try simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false,
  or_assoc, forall_eq_or_imp, forall_eq, List.nil_append, List.append_nil, Far, UInt64.toNat_add, UInt64.reduceToNat]); omega))

theorem Changed.key {s t : SvmState} {lo : Nat} {fs : List UInt64} (h : Changed s t lo fs) {a : UInt64}
    (ha : s.stackSp.toNat ≤ a.toNat) (ha' : a.toNat + 40 < 2 ^ 64)
    (hf : ∀ f ∈ fs, (a.toNat + 32 ≤ f.toNat ∨ f.toNat + 8 ≤ a.toNat) ∧ f.toNat + 8 < 2 ^ 64) :
    Kit.key t a = Kit.key s a := by
  unfold Kit.key
  have e8 : (a + 8).toNat = a.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  have e16 : (a + 16).toNat = a.toNat + 16 := by rw [UInt64.toNat_add]; simp; omega
  have e24 : (a + 24).toNat = a.toNat + 24 := by rw [UInt64.toNat_add]; simp; omega
  have g : ∀ (r : UInt64) (c : Nat), r.toNat = a.toNat + c → c ≤ 24 → ∀ f ∈ fs, Far r f := by
    intro r c hr hc f hf'
    obtain ⟨h1, h2⟩ := hf f hf'
    exact ⟨by omega, by omega, h2⟩
  rw [h.read ha (by omega) (g a 0 rfl (by omega)), h.read (by omega) (by omega) (g _ 8 e8 (by omega)),
    h.read (by omega) (by omega) (g _ 16 e16 (by omega)), h.read (by omega) (by omega) (g _ 24 e24 (by omega))]

end Link
