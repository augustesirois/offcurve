import Kit
import Program
import Link.Basic
import Link.Steps
import Link.Close
import Link.Take

/-!
# `cancel`, whole

What a successful `cancel` did, byte for byte: the seller signed; the offer was an open offer of this program
naming this seller, mint, vault and token program; every token in the vault went to the seller's token account;
the vault closed with all its lamports to the seller; the offer's data was zeroed and all its lamports went to
the seller; nothing else changed outside the stack, the closed vault and the zeroed offer.
-/

namespace Link

open LeanSVM LeanSVM.CPI Kit

/-- `zeroWords base off n` writes `n` zero words from `base + off`, and nothing else. -/
theorem zeroWords_ok : ∀ (m : Nat) {base off n : UInt64} {s s' : SvmState} {u : Unit}, n.toNat = m →
    (base + off).toNat + 8 * m < 2 ^ 64 → zeroWords base off n s = .ok u s' →
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, x.toNat < (base + off).toNat ∨ (base + off).toNat + 8 * m ≤ x.toNat → s'.mem x = s.mem x) ∧
    (∀ i < m, s'.readU64 (base + off + UInt64.ofNat (8 * i)) = 0) := by
  intro m
  induction m with
  | zero =>
    intro base off n s s' u hn hw h
    have : n = 0 := UInt64.toNat_inj.mp (by simpa using hn)
    subst this
    rw [zeroWords] at h
    simp only [beq_self_eq_true, dite_true] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro base off n s s' u hn hw h
    have hne : (n == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h0; subst h0; simp at hn
    rw [zeroWords] at h
    simp only [hne, Bool.false_eq_true, dite_false] at h
    obtain ⟨_, s1, h1, h2⟩ := bind_ok h
    simp only [storeU64, rawStoreU64, SvmStep.ok.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    have hn' : (n - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    have ih' := @ih base (off + 8)
    rw [show base + (off + 8) = base + off + 8 from (UInt64.add_assoc _ _ _).symm] at ih'
    clear ih
    generalize base + off = p at *
    have e8 : (p + 8).toNat = p.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨a1, a2, a3, a4⟩ := ih' hn' (by rw [e8]; omega) h2
    have hA : p ≤ 0xFFFFFFFFFFFFFFF7 := by rw [UInt64.le_iff_toNat_le]; simp; omega
    have fr : ∀ x : UInt64, x.toNat < p.toNat ∨ p.toNat + 8 * (m + 1) ≤ x.toNat → s'.mem x = s.mem x := by
      intro x hx
      rw [a3 x (by rw [e8]; omega)]
      apply mem_writeU64_outside _ _ _ _ hA
      rcases hx with hx | hx
      · left; rw [UInt64.lt_iff_toNat_lt]; exact hx
      · right; rw [UInt64.le_iff_toNat_le, e8]; omega
    refine ⟨a1, a2, fr, fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [show p + UInt64.ofNat (8 * 0) = p by simp]
      rw [readU64_congr (s := s.writeU64 p 0) (fun k hk => a3 _ (by
        have := UInt64.lt_iff_toNat_lt.mp hk
        rw [e8, UInt64.toNat_add]; simp at this ⊢; omega)), readU64_writeU64_same]
    | succ j =>
      have := a4 j (by omega)
      rwa [show p + 8 + UInt64.ofNat (8 * j) = p + UInt64.ofNat (8 * (j + 1)) by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat]; omega] at this

/-! ## Changes to named byte ranges -/

/-- From `s` to `t`: the call handler is the same, the stack pointer went down to no lower than `lo`, and the only
bytes that changed are in `[lo, sp)` or in one of the ranges `rs` (start, length). -/
def ChangedL (s t : SvmState) (lo : Nat) (rs : List (UInt64 × Nat)) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ lo ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
  ∀ x : UInt64, (x.toNat < lo ∨ s.stackSp.toNat ≤ x.toNat) →
    (∀ p ∈ rs, x.toNat < p.1.toNat ∨ p.1.toNat + p.2 ≤ x.toNat) → t.mem x = s.mem x

theorem ChangedL.refl (s : SvmState) (lo : Nat) (h : lo ≤ s.stackSp.toNat) : ChangedL s s lo [] :=
  ⟨rfl, h, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem ChangedL.trans {s t u : SvmState} {a b : Nat} {rs qs : List (UInt64 × Nat)} (h1 : ChangedL s t a rs)
    (h2 : ChangedL t u b qs) : ChangedL s u (min a b) (rs ++ qs) := by
  obtain ⟨c1, l1, u1, m1⟩ := h1
  obtain ⟨c2, l2, u2, m2⟩ := h2
  refine ⟨c2.trans c1, by omega, by omega, fun x hx ho => ?_⟩
  rw [m2 x (by omega) (fun p hp => ho p (List.mem_append_right _ hp)),
    m1 x (by omega) (fun p hp => ho p (List.mem_append_left _ hp))]

theorem ChangedL.read {s t : SvmState} {lo : Nat} {rs : List (UInt64 × Nat)} (h : ChangedL s t lo rs) {r : UInt64}
    (hr : s.stackSp.toNat ≤ r.toNat) (hr' : r.toNat + 8 < 2 ^ 64)
    (hf : ∀ p ∈ rs, r.toNat + 8 ≤ p.1.toNat ∨ p.1.toNat + p.2 ≤ r.toNat) :
    t.readU64 r = s.readU64 r :=
  readU64_congr fun k hk => h.2.2.2 _ (Or.inr (by
    have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega))
    (fun p hp => by
      have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this ⊢
      have := hf p hp; omega)

theorem ChangedL.key {s t : SvmState} {lo : Nat} {rs : List (UInt64 × Nat)} (h : ChangedL s t lo rs) {a : UInt64}
    (ha : s.stackSp.toNat ≤ a.toNat) (ha' : a.toNat + 40 < 2 ^ 64)
    (hf : ∀ p ∈ rs, a.toNat + 32 ≤ p.1.toNat ∨ p.1.toNat + p.2 ≤ a.toNat) :
    Kit.key t a = Kit.key s a := by
  unfold Kit.key
  have e : ∀ c : UInt64, c.toNat ≤ 24 → (a + c).toNat = a.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have g : ∀ c : UInt64, c.toNat ≤ 24 → t.readU64 (a + c) = s.readU64 (a + c) := fun c hc =>
    h.read (by rw [e c hc]; omega) (by rw [e c hc]; omega) (fun p hp => by rw [e c hc]; have := hf p hp; omega)
  have g0 := g 0 (by decide)
  rw [UInt64.add_zero] at g0
  rw [g0, g 8 (by decide), g 16 (by decide), g 24 (by decide)]

/-- An 8-byte field as a range. -/
theorem outside_of {x a : UInt64} (ha : a.toNat + 8 < 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    Outside x a := by
  unfold Outside
  rcases h with h | h
  · left; exact UInt64.lt_iff_toNat_lt.mpr h
  · right; rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega

theorem not_sub_lt {x a n : UInt64} (ha : a.toNat + n.toNat ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + n.toNat ≤ x.toNat) : ¬ x - a < n := by
  intro hl
  have := UInt64.lt_iff_toNat_lt.mp hl
  rw [UInt64.toNat_sub] at this
  have hxl : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hal : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  · rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- A word or key at a fixed offset lies clear of every range in a list: arithmetic on the addresses. -/
macro "farL" : tactic => `(tactic| ((try simp only [List.mem_cons, List.mem_nil_iff, or_false, or_assoc, forall_eq_or_imp, forall_eq, List.mem_append, List.nil_append, List.cons_append, UInt64.toNat_add, UInt64.reduceToNat]); omega))

/-- Every check `cancel` makes, as facts about the state before it: the seller signed; the offer is an open offer
of this program (168 bytes, status 1, writable); the seller, mint and vault passed are the ones the offer names;
the token program is the one the offer was made with. -/
def CancelChecks (s : SvmState) (seller offer mint vault tokProg : AccountView) (progId : Ptr) : Prop :=
    s.readU8 (seller + 1) ≠ 0 ∧ s.readU8 (offer + 2) ≠ 0 ∧ key s (offer + 40) = key s progId ∧
    s.readU64 (offer + 80) = 168 ∧ s.readU8 (offer + 88) = 1 ∧
    key s (offer + 96) = key s (seller + 8) ∧ key s (offer + 128) = key s (mint + 8) ∧
    key s (offer + 160) = key s (vault + 8) ∧
    ((key s (tokProg + 8) = tokenProgramKey ∧ s.readU8 (offer + 91) = 0) ∨
      (key s (tokProg + 8) = token2022Key ∧ s.readU8 (offer + 91) = 1))

set_option maxHeartbeats 8000000 in
/-- What `cancel` does, once its accounts are found. -/
theorem cancelWith_ok {seller offer auth mint vault sellerTok tokProg : AccountView} {progId : Ptr}
    {s s' : SvmState} {u : Unit}
    (hsp : 1024 ≤ s.stackSp.toNat)
    (hab : ∀ a ∈ [seller, offer, auth, mint, vault, sellerTok, tokProg], AboveStack s.stackSp a)
    (hspread : Spread [seller, offer, auth, mint, vault, sellerTok, tokProg])
    (hvlen : vault.toNat + 88 + (s.readU64 (vault + 80)).toNat + 8 ≤ sellerTok.toNat)
    (hT : TransferCheckedSpec s.cpiHandler (key s (tokProg + 8)))
    (hC : CloseAccountSpec s.cpiHandler (key s (tokProg + 8)))
    (hmax : s.readU64 (vault + 80) ≤ 10485760 ∧ s.readU64 (sellerTok + 80) ≤ 10485760)
    (h : Program.cancelWith seller offer auth mint vault sellerTok tokProg progId s = .ok u s') :
    CancelChecks s seller offer mint vault tokProg progId ∧
    (s'.readU64 (seller + 72)).toNat =
      (s.readU64 (seller + 72)).toNat + (s.readU64 (vault + 72)).toNat + (s.readU64 (offer + 72)).toNat ∧
    s'.readU64 (vault + 72) = 0 ∧ s'.readU64 (offer + 72) = 0 ∧
    (s'.readU64 (sellerTok + 152)).toNat = (s.readU64 (sellerTok + 152)).toNat + (s.readU64 (vault + 152)).toNat ∧
    (∀ i < 21, s'.readU64 (offer + 88 + UInt64.ofNat (8 * i)) = 0) ∧
    (∀ x : UInt64, x.toNat < s.stackSp.toNat - 1024 ∨ s.stackSp.toNat ≤ x.toNat →
      (∀ p ∈ [(seller + 72, 8), (sellerTok + 152, 8), (offer + 72, 8), (offer + 88, 168),
          (vault + 40, 48 + (s.readU64 (vault + 80)).toNat), (vault + 152, 8)],
        x.toNat < p.1.toNat ∨ p.1.toNat + p.2 ≤ x.toNat) →
      s'.mem x = s.mem x) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hab
  obtain ⟨aS, aO, aA, aM, aV, aT, aP⟩ := hab
  simp only [Spread, and_true] at hspread
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hspread
  unfold Program.cancelWith at h
  simp only [Program.checkOffer, Program.checkNamed,
    AccountView.isSigner, AccountView.isWritable, AccountView.ownerPtr, AccountView.keyPtr, AccountView.dataPtr,
    AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64, AccountView.lamports, bind_assoc',
    require_bind, pubkeyEq_bind, keyIs_bind, rawLoadU8_bind, rawLoadU64_bind, pure_bind', fail_bind,
    ite_err_eq_ok, ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accOwnerOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accKeyOffset, ABI.accLamportsOffset, Program.oSize, Program.oStatus, Program.oSeller,
    Program.oMint, Program.oVault, Program.oTokProg, Program.oBump, Program.oDecimals,
    UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, k0⟩ := h
  obtain ⟨code, s1, hc, k1⟩ := bind_ok k0
  obtain ⟨e1, hcode⟩ := tokProgCode_ok hc
  subst e1
  simp only [rawLoadU8_bind, require_bind, rawLoadU64_bind, bind_assoc', ite_err_eq_ok] at k1
  obtain ⟨c9, k2⟩ := k1
  simp only [bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hChk : CancelChecks s1 seller offer mint vault tokProg progId := by
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, ?_⟩
    rcases hcode with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨k, c9.symm⟩
    · exact Or.inr ⟨k, c9.symm⟩
  unfold AboveStack at aS aO aA aM aV aT aP
  generalize s1.readU8 (offer + 90) = dec at k2
  generalize s1.readU8 (offer + 89) = bump at k2
  -- the tokens, if any
  obtain ⟨s2, C12, hTok, k3⟩ : ∃ s2, ChangedL s1 s2 (s1.stackSp.toNat - 448) [(vault + 152, 8), (sellerTok + 152, 8)] ∧
      (s2.readU64 (sellerTok + 152)).toNat =
        (s1.readU64 (sellerTok + 152)).toNat + (s1.readU64 (vault + 152)).toNat ∧
      (do Program.closeVaultSigned tokProg vault seller auth (offer + 8) bump
          zeroWords (offer + 88) 0 ((168 : UInt64) >>> 3)
          let l ← rawLoadU64 (offer + 72)
          moveLamports offer seller l) s2 = .ok u s' := by
    split at k2
    · obtain ⟨_, s2, ht, k3⟩ := bind_ok k2
      obtain ⟨TM, -, e5, h5⟩ := tokenTransferCheckedSigned_ok (s := s1) (P := fun _ _ _ => True) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by simp only [UInt64.toNat_add]; simp; omega, by simp only [UInt64.toNat_add]; simp; omega⟩
        hT rfl (by apply Far.apart; far) hmax (fun _ _ => trivial) ht
      obtain ⟨-, -, -, -, v1, -, v2, -, vF⟩ := TM
      have e448 : (s1.stackSp - 448).toNat = s1.stackSp.toNat - 448 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
      have sp2 : s2.stackSp.toNat = s1.stackSp.toNat - 448 := by rw [e5, e448]
      refine ⟨s2, ⟨h5, by omega, by omega, fun x hx ho => vF x (by rw [e448]; exact hx)
        (outside_of (by far) (ho (vault + 152, 8) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true]))) (outside_of (by far) (ho (sellerTok + 152, 8) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true])))⟩,
        v2, k3⟩
    · have : s1.readU64 (vault + 152) = 0 := by
        rename_i hn
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, Nat.not_lt, Nat.le_zero] at hn
        exact UInt64.toNat_inj.mp (by rw [hn, UInt64.toNat_zero])
      refine ⟨s1, ⟨rfl, by omega, Nat.le_refl _, fun _ _ _ => rfl⟩, by rw [this]; simp, k2⟩
  have sp2a := C12.2.1
  have sp2b := C12.2.2.1
  have hlen2 : s2.readU64 (vault + 80) = s1.readU64 (vault + 80) := C12.read (by farL) (by farL) (by farL)
  -- the vault closes
  obtain ⟨_, s3, hcl, k4⟩ := bind_ok k3
  have kT : key s2 (tokProg + 8) = key s1 (tokProg + 8) := C12.key (by farL) (by farL) (by farL)
  obtain ⟨w1, w2, w3, w4, w5⟩ := closeVaultSigned_ok (s := s2) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by rw [C12.1, kT]; exact hC) (by apply Far.apart; far) hcl
  rw [hlen2] at w3
  have e352 : (s2.stackSp - 352).toNat = s2.stackSp.toNat - 352 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have sp3 : s3.stackSp.toNat = s2.stackSp.toNat - 352 := by rw [w4, e352]
  have hL := hmax.1
  rw [UInt64.le_iff_toNat_le] at hL
  simp only [UInt64.reduceToNat] at hL
  have C23 : ChangedL s2 s3 (s2.stackSp.toNat - 352)
      [(seller + 72, 8), (vault + 40, 48 + (s1.readU64 (vault + 80)).toNat)] := by
    refine ⟨w5, Nat.le_of_eq sp3.symm, by rw [sp3]; exact Nat.sub_le _ _, fun x hx ho => w3 x (by rw [e352]; exact hx)
      (outside_of (by far) (ho (seller + 72, 8) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true]))) ?_⟩
    have hv := ho (vault + 40, 48 + (s1.readU64 (vault + 80)).toNat) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true])
    simp only [UInt64.toNat_add, UInt64.reduceToNat] at hv
    rintro (c | c | c)
    · exact not_sub_lt (n := 32) (by farL) (by farL) c
    · exact not_sub_lt (n := 16) (by farL) (by farL) c
    · exact not_sub_lt (by farL) (by farL) c
  -- the offer's data is zeroed
  obtain ⟨_, s4, hz, k5⟩ := bind_ok k4
  obtain ⟨z1, z2, z3, z4⟩ := zeroWords_ok 21 rfl (by farL) hz
  simp only [UInt64.add_zero] at z3 z4
  have C34 : ChangedL s3 s4 s3.stackSp.toNat [(offer + 88, 168)] := by
    refine ⟨z2, by rw [z1]; exact Nat.le_refl _, by rw [z1]; exact Nat.le_refl _, fun x _ ho => z3 x ?_⟩
    have := ho (offer + 88, 168) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true])
    exact this
  -- the offer's lamports go to the seller
  obtain ⟨l, s4, hl, k6⟩ := bind_ok k5
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  obtain ⟨m1, -, m2, -, m3, m4⟩ := moveLamports_ok (by simp only [ABI.accLamportsOffset]; apply Far.apart; far) k6
  simp only [ABI.accLamportsOffset] at m3
  have sp4 : s4.stackSp.toNat = s3.stackSp.toNat := by rw [z1]
  have m4sp : s'.stackSp = s4.stackSp := by have := congrArg SvmState.stackSp m4; exact this
  have m4h : s'.cpiHandler = s4.cpiHandler := by have := congrArg SvmState.cpiHandler m4; exact this
  have C45 : ChangedL s4 s' s4.stackSp.toNat [(offer + 72, 8), (seller + 72, 8)] :=
    ⟨m4h, by rw [m4sp]; exact Nat.le_refl _, by rw [m4sp]; exact Nat.le_refl _, fun x _ ho => m3 x (outside_of (by far) (ho (offer + 72, 8) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true])))
      (outside_of (by far) (ho (seller + 72, 8) (by simp only [List.mem_cons, List.mem_nil_iff, true_or, or_true])))⟩
  have sp5 : s'.stackSp.toNat = s4.stackSp.toNat := by rw [m4sp]
  have Cfin := ((C12.trans C23).trans C34).trans C45
  simp only [bal, ABI.accLamportsOffset] at m1 m2
  -- the values
  have eS4 : s4.readU64 (seller + 72) = s3.readU64 (seller + 72) := C34.read (by farL) (by farL) (by farL)
  have eS2 : s2.readU64 (seller + 72) = s1.readU64 (seller + 72) := C12.read (by farL) (by farL) (by farL)
  have eV2 : s2.readU64 (vault + 72) = s1.readU64 (vault + 72) := C12.read (by farL) (by farL) (by farL)
  have eO4 : s4.readU64 (offer + 72) = s3.readU64 (offer + 72) := C34.read (by farL) (by farL) (by farL)
  have eO3 : s3.readU64 (offer + 72) = s2.readU64 (offer + 72) := C23.read (by farL) (by farL) (by farL)
  have eO2 : s2.readU64 (offer + 72) = s1.readU64 (offer + 72) := C12.read (by farL) (by farL) (by farL)
  have eVf : s'.readU64 (vault + 72) = s4.readU64 (vault + 72) := C45.read (by farL) (by farL) (by farL)
  have eV4 : s4.readU64 (vault + 72) = s3.readU64 (vault + 72) := C34.read (by farL) (by farL) (by farL)
  have eTf : s'.readU64 (sellerTok + 152) = s4.readU64 (sellerTok + 152) := C45.read (by farL) (by farL) (by farL)
  have eT4 : s4.readU64 (sellerTok + 152) = s3.readU64 (sellerTok + 152) := C34.read (by farL) (by farL) (by farL)
  have eT3 : s3.readU64 (sellerTok + 152) = s2.readU64 (sellerTok + 152) := C23.read (by farL) (by farL) (by farL)
  refine ⟨hChk, ?_, ?_, ?_, ?_, fun i hi => ?_, fun x hx ho => ?_⟩
  · rw [m2, eS4, w2, eS2, eV2, eO4, eO3, eO2]
  · rw [eVf, eV4, w1]
  · apply UInt64.toNat_inj.mp; rw [m1]; simp
  · rw [eTf, eT4, eT3, hTok]
  · have ei : (offer + 88 + UInt64.ofNat (8 * i)).toNat = offer.toNat + 88 + 8 * i := by
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat]; simp; omega
    rw [C45.read (by rw [ei]; omega) (by rw [ei]; omega) (by rw [ei]; farL), z4 i hi]
  · refine Cfin.2.2.2 x (by omega) (fun p hp => ho p ?_)
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.nil_append, or_assoc] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `cancel` reads its seven accounts in order, then runs `cancelWith` on them in the same state. -/
theorem cancel_accounts {a0 : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : Program.cancel a0 progId s = .ok u s') :
    ∃ offer auth mint vault sellerTok tokProg : AccountView,
      Program.cancelWith a0 offer auth mint vault sellerTok tokProg progId s = .ok u s' := by
  unfold Program.cancel at h
  obtain ⟨w1, s1, n1, h⟩ := bind_ok h; cases next_state n1
  obtain ⟨w2, s2, n2, h⟩ := bind_ok h; cases next_state n2
  obtain ⟨w3, s3, n3, h⟩ := bind_ok h; cases next_state n3
  obtain ⟨w4, s4, n4, h⟩ := bind_ok h; cases next_state n4
  obtain ⟨w5, s5, n5, h⟩ := bind_ok h; cases next_state n5
  obtain ⟨w6, s6, n6, h⟩ := bind_ok h; cases next_state n6
  exact ⟨w1, w2, w3, w4, w5, w6, h⟩

end Link
