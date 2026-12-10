import Link.Steps
import Link.System

/-!
# `take`, the whole instruction
-/

namespace Link

open LeanSVM LeanSVM.CPI Kit

/-- SPL Token's and Token-2022's ids, as four words. -/
def token2022Key : UInt64 × UInt64 × UInt64 × UInt64 := (TOKEN_2022_W0, TOKEN_2022_W1, TOKEN_2022_W2, TOKEN_2022_W3)

theorem tokProgCode_ok {tp : AccountView} {v : UInt8} {s s' : SvmState} (h : Program.tokProgCode tp s = .ok v s') :
    s' = s ∧ ((key s (tp + 8) = tokenProgramKey ∧ v = 0) ∨ (key s (tp + 8) = token2022Key ∧ v = 1)) := by
  unfold Program.tokProgCode AccountView.keyPtr at h
  simp only [ABI.accKeyOffset, keyIs_bind] at h
  by_cases h1 : key s (tp + 8) = tokenProgramKey
  · have h1' := h1; simp only [tokenProgramKey] at h1'
    simp only [h1', decide_true, ite_true, pure_apply, SvmStep.ok.injEq] at h
    exact ⟨h.2.symm, Or.inl ⟨h1, h.1.symm⟩⟩
  · have h1' := h1; simp only [tokenProgramKey] at h1'
    simp only [h1', decide_false, Bool.false_eq_true, ite_false, keyIs_bind] at h
    by_cases h2 : key s (tp + 8) = token2022Key
    · have h2' := h2; simp only [token2022Key] at h2'
      simp only [h2', decide_true, ite_true, pure_apply, SvmStep.ok.injEq] at h
      exact ⟨h.2.symm, Or.inr ⟨h2, h.1.symm⟩⟩
    · have h2' := h2; simp only [token2022Key] at h2'
      simp only [h2', decide_false, Bool.false_eq_true, ite_false] at h
      cases h

/-- What the price check established, in numbers. -/
def QuoteOk (qty maxPay amount price sold c : UInt64) : Prop :=
  0 < qty.toNat ∧ sold.toNat ≤ amount.toNat ∧ qty.toNat ≤ amount.toNat - sold.toNat ∧
  c.toNat = (qty.toNat * price.toNat + amount.toNat - 1) / amount.toNat ∧
  c.toNat + c.toNat * 50 / 10000 ≤ maxPay.toNat

/-- Every check `take` makes, as facts about the state before it: the buyer signed; the offer is an open offer of
this program (168 bytes, status 1, writable); the seller, mint and vault passed are the ones the offer names; the
token program is the one the offer was made with; the System program and the fee box are the real ones; a private
offer's taker is the buyer; an offer that expires has not. -/
def TakeChecks (s : SvmState) (buyer offer seller mint vault feeBox tokProg sysProg : AccountView) (progId : Ptr) :
    Prop :=
    s.readU8 (buyer + 1) ≠ 0 ∧ s.readU8 (offer + 2) ≠ 0 ∧ key s (offer + 40) = key s progId ∧
    s.readU64 (offer + 80) = 168 ∧ s.readU8 (offer + 88) = 1 ∧
    key s (offer + 96) = key s (seller + 8) ∧ key s (offer + 128) = key s (mint + 8) ∧
    key s (offer + 160) = key s (vault + 8) ∧
    ((key s (tokProg + 8) = tokenProgramKey ∧ s.readU8 (offer + 91) = 0) ∨
      (key s (tokProg + 8) = token2022Key ∧ s.readU8 (offer + 91) = 1)) ∧
    key s (sysProg + 8) = (0, 0, 0, 0) ∧
    key s (feeBox + 8) = (Program.FEE_BOX0, Program.FEE_BOX1, Program.FEE_BOX2, Program.FEE_BOX3) ∧
    key s (feeBox + 40) = key s progId ∧
    (s.readU8 (offer + 93) = 1 → key s (offer + 192) = key s (buyer + 8)) ∧
    (s.readU8 (offer + 92) = 1 → s.unixTimestamp < s.readU64 (offer + 248))

/-- If `take`'s checks pass, every one of them held in the state before, and only the stack changed. -/
theorem takeCheck_ok {buyer offer seller mint vault feeBox tokProg sysProg : AccountView} {progId ix : Ptr}
    {s s' : SvmState} {c : UInt64} (hsp : 64 ≤ s.stackSp.toNat)
    (h : Program.takeCheck buyer offer seller mint vault feeBox tokProg sysProg progId ix s = .ok c s') :
    TakeChecks s buyer offer seller mint vault feeBox tokProg sysProg progId ∧
    QuoteOk (s.readU64 (ix + 8)) (s.readU64 (ix + 16)) (s.readU64 (offer + 224)) (s.readU64 (offer + 232))
      (s.readU64 (offer + 240)) c ∧
    Kept s s' (s.stackSp.toNat - 56) := by
  unfold Program.takeCheck at h
  simp only [Program.checkOffer, Program.checkNamed, checkSystemProg_bind,
    AccountView.isSigner, AccountView.isWritable, AccountView.ownerPtr, AccountView.keyPtr, AccountView.dataPtr,
    AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64, loadU64, bind_assoc',
    require_bind, bind_ite, pubkeyEq_bind, keyIs_bind, rawLoadU8_bind, rawLoadU64_bind, pure_bind', fail_bind,
    ite_err_eq_ok, ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accOwnerOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accKeyOffset, Program.oSize, Program.oStatus, Program.oSeller, Program.oMint,
    Program.oVault, Program.oTokProg, Program.oPrivate, Program.oTaker, Program.oAmount, Program.oPrice,
    Program.oSold, Program.oExpires, Program.oExpiry, UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, k0⟩ := h
  obtain ⟨code, s1, hc, k1⟩ := bind_ok k0
  obtain ⟨e1, hcode⟩ := tokProgCode_ok hc
  subst e1
  simp only [rawLoadU8_bind, require_bind, checkSystemProg_bind, keyIs_bind, pubkeyEq_bind, rawLoadU64_bind,
    bind_assoc', bind_ite, ite_err_eq_ok] at k1
  obtain ⟨c9, c10, c11, c12, c13, k2⟩ := k1
  simp only [bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c11 c12
  have hq : ∀ {t : SvmState}, 16 ≤ t.stackSp.toNat → s1.stackSp.toNat - 40 ≤ t.stackSp.toNat →
      Kept s1 t (s1.stackSp.toNat - 40) →
      Program.quote (s1.readU64 (ix + 8)) (s1.readU64 (ix + 16)) (s1.readU64 (offer + 224))
        (s1.readU64 (offer + 232)) (s1.readU64 (offer + 240)) t = .ok c s' →
      QuoteOk (s1.readU64 (ix + 8)) (s1.readU64 (ix + 16)) (s1.readU64 (offer + 224))
        (s1.readU64 (offer + 232)) (s1.readU64 (offer + 240)) c ∧ Kept s1 s' (s1.stackSp.toNat - 56) := by
    intro t ht1 ht2 hk hqt
    obtain ⟨a1, a2, a3, a4, a5, K⟩ := quote_ok ht1 hqt
    exact ⟨⟨a1, a2, a3, a4, a5⟩, (hk.trans K).mono (by omega)⟩
  have hexp : s1.readU8 (offer + 92) = 1 → s1.unixTimestamp < s1.readU64 (offer + 248) ∧
      QuoteOk (s1.readU64 (ix + 8)) (s1.readU64 (ix + 16)) (s1.readU64 (offer + 224))
        (s1.readU64 (offer + 232)) (s1.readU64 (offer + 240)) c ∧ Kept s1 s' (s1.stackSp.toNat - 56) := by
    intro he
    simp only [he, beq_self_eq_true, ite_true] at k2
    obtain ⟨now, s2, hn, k3⟩ := bind_ok k2
    obtain ⟨hnow, K2⟩ := nowUnix_ok (by omega) hn
    obtain ⟨_, s3, hr, k4⟩ := bind_ok k3
    obtain ⟨hlive, e3⟩ := require_ok hr
    subst e3 hnow
    have := K2.2.1
    refine ⟨?_, hq (by omega) (by omega) K2 k4⟩
    simpa [Program.liveOk, he, UInt64.lt_iff_toNat_lt] using hlive
  have hq2 : QuoteOk (s1.readU64 (ix + 8)) (s1.readU64 (ix + 16)) (s1.readU64 (offer + 224))
        (s1.readU64 (offer + 232)) (s1.readU64 (offer + 240)) c ∧ Kept s1 s' (s1.stackSp.toNat - 56) := by
    by_cases he : s1.readU8 (offer + 92) = 1
    · exact (hexp he).2
    · have : (s1.readU8 (offer + 92) == 1) = false := by simpa using he
      simp only [this, Bool.false_eq_true, ite_false] at k2
      exact hq (by omega) (by omega) ((Kept.refl s1).mono (by omega)) k2
  refine ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, ?_, c10, c11, c12, ?_, fun he => (hexp he).1⟩, hq2.1, hq2.2⟩
  · rcases hcode with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨k, c9.symm⟩
    · exact Or.inr ⟨k, c9.symm⟩
  · intro hp
    simpa [Program.takerOk, hp] using c13

/-- A call's frame, as `Changed`: `t`'s stack pointer is `k` below `s`'s, and only `[sp - k, sp)` and the fields
`a`, `b` changed. -/
theorem changed_two {s t : SvmState} {k a b : UInt64} (hk : k.toNat ≤ s.stackSp.toNat)
    (hst : t.stackSp = s.stackSp - k) (hc : t.cpiHandler = s.cpiHandler)
    (hm : ∀ x : UInt64, x.toNat < (s.stackSp - k).toNat ∨ s.stackSp.toNat ≤ x.toNat → Outside x a → Outside x b →
      t.mem x = s.mem x) :
    Changed s t (s.stackSp.toNat - k.toNat) [a, b] := by
  have e : (s.stackSp - k).toNat = s.stackSp.toNat - k.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hk)
  refine ⟨hc, by rw [hst, e]; omega, by rw [hst, e]; omega, fun x hx ho => ?_⟩
  exact hm x (by rw [e]; exact hx) (ho a (by simp)) (ho b (by simp))

/-- The accounts, then the instruction data, lie in this order, each at least 512 bytes after the one before, as
the runtime lays them out: each account's entry in the input is over 10 KB long. -/
def Spread : List UInt64 → Prop
  | a :: b :: rest => a.toNat + 512 ≤ b.toNat ∧ Spread (b :: rest)
  | _ => True

set_option maxHeartbeats 4000000 in
/-- What `take` does, once its accounts are found.

Assumed: the accounts and the instruction data lie above the stack pointer, 512 bytes or more apart; 1 KB of
stack; the System program's `Transfer` and the token program's `TransferChecked` behave as `SystemTransferSpec`
and `Kit.TransferCheckedSpec` describe; the vault's and the buyer's token account's data are within Solana's
10 MiB.

Then, if `take` succeeds: every check of `TakeChecks` held, and with `c` the price the checks fixed, `f` its fee
and `qty` the quantity asked: the buyer paid exactly `c + f`, the seller got `c`, the fee box `f`; the vault gave
exactly `qty` tokens and the buyer's token account got them; the offer's count of sold tokens went up by `qty`;
and no other byte of memory changed, but the stack the calls used. -/
theorem takeWith_ok {buyer offer seller auth mint vault buyerTok feeBox tokProg sysProg : AccountView}
    {progId ix : Ptr} {s s' : SvmState} {u : Unit}
    (hsp : 1024 ≤ s.stackSp.toNat)
    (hab : ∀ a ∈ [buyer, offer, seller, auth, mint, vault, buyerTok, feeBox, tokProg, sysProg, ix],
      AboveStack s.stackSp a)
    (hspread : Spread [buyer, offer, seller, auth, mint, vault, buyerTok, feeBox, tokProg, sysProg, ix])
    (hS : SystemTransferSpec s.cpiHandler) (hT : TransferCheckedSpec s.cpiHandler (key s (tokProg + 8)))
    (hmax : s.readU64 (vault + 80) ≤ 10485760 ∧ s.readU64 (buyerTok + 80) ≤ 10485760)
    (h : Program.takeWith buyer offer seller auth mint vault buyerTok feeBox tokProg sysProg progId ix s = .ok u s') :
    TakeChecks s buyer offer seller mint vault feeBox tokProg sysProg progId ∧
    ∃ c : UInt64,
      QuoteOk (s.readU64 (ix + 8)) (s.readU64 (ix + 16)) (s.readU64 (offer + 224)) (s.readU64 (offer + 232))
        (s.readU64 (offer + 240)) c ∧
      (s'.readU64 (buyer + 72)).toNat =
        (s.readU64 (buyer + 72)).toNat - c.toNat - c.toNat * 50 / 10000 ∧
      (s'.readU64 (seller + 72)).toNat = (s.readU64 (seller + 72)).toNat + c.toNat ∧
      (s'.readU64 (feeBox + 72)).toNat = (s.readU64 (feeBox + 72)).toNat + c.toNat * 50 / 10000 ∧
      (s'.readU64 (vault + 152)).toNat = (s.readU64 (vault + 152)).toNat - (s.readU64 (ix + 8)).toNat ∧
      (s'.readU64 (buyerTok + 152)).toNat = (s.readU64 (buyerTok + 152)).toNat + (s.readU64 (ix + 8)).toNat ∧
      s'.readU64 (offer + 240) = s.readU64 (offer + 240) + s.readU64 (ix + 8) ∧
      (∀ x : UInt64, x.toNat < s.stackSp.toNat - 1024 ∨ s.stackSp.toNat ≤ x.toNat →
        (∀ a ∈ [buyer + 72, seller + 72, feeBox + 72, vault + 152, buyerTok + 152, offer + 240], Outside x a) →
        s'.mem x = s.mem x) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hab
  obtain ⟨aB, aO, aS, aA, aM, aV, aT, aF, aP, aY, aI⟩ := hab
  simp only [Spread, and_true] at hspread
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hspread
  unfold Program.takeWith at h
  obtain ⟨c, s1, hc, k1⟩ := bind_ok h
  obtain ⟨hChk, hQ, K1⟩ := takeCheck_ok (by omega) hc
  have cSys := hChk.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f, s2, hf, k2⟩ := bind_ok k1
  obtain ⟨hfv, K2⟩ := feeOf_ok (by obtain ⟨_, l, _, _⟩ := K1; omega) hf
  have K12 := K1.trans K2
  simp only [loadU64, AccountView.readDataU64, AccountView.readDataU8, AccountView.keyPtr, rawLoadU64_bind,
    rawLoadU8_bind, bind_assoc', ABI.accDataOffset, ABI.accKeyOffset, Program.oSold, Program.oBump,
    Program.oDecimals, UInt64.add_assoc, UInt64.reduceAdd] at k2
  unfold AboveStack at aB aO aS aA aM aV aT aF aP aY aI
  have hs1 := K1.2.1
  have hs2 := K2.2.1
  have hs2' := K12.2.2.1
  -- the values read before the calls are the ones in `s`
  have eQ : s2.readU64 (ix + 8) = s.readU64 (ix + 8) := K12.read (by simp only [UInt64.toNat_add]; simp; omega)
    (by simp only [UInt64.toNat_add]; simp; omega)
  have eSold : s2.readU64 (offer + 240) = s.readU64 (offer + 240) := K12.read
    (by simp only [UInt64.toNat_add]; simp; omega) (by simp only [UInt64.toNat_add]; simp; omega)
  rw [eQ, eSold] at k2
  generalize s2.readU8 (offer + 90) = dec at k2
  generalize s2.readU8 (offer + 89) = bump at k2
  have C0 : Changed s s2 (min (s.stackSp.toNat - 56) (s1.stackSp.toNat - 8)) [] := K12.changed
  have sp2 : s2.stackSp.toNat ≤ s.stackSp.toNat := K12.2.2.1
  -- the price to the seller
  obtain ⟨_, s3, ht1, k3⟩ := bind_ok k2
  obtain ⟨b1, -, b2, b3, b4, b5⟩ := systemTransfer_ok (s := s2) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (K12.1 ▸ hS)
    (by rw [K12.key (by far) (by far)]; exact cSys) (by apply Far.apart; far) ht1
  have C23 := changed_two (by simp; omega) b4 b5 b3
  simp only [UInt64.reduceToNat] at C23
  have C03 := C0.trans C23
  have sp3 : s3.stackSp.toNat = s2.stackSp.toNat - 200 := by
    rw [b4]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  -- the fee to the fee box
  obtain ⟨_, s4, ht2, k4⟩ := bind_ok k3
  obtain ⟨d1, -, d2, d3, d4, d5⟩ := systemTransfer_ok (s := s3) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [C03.1]; exact hS)
    (by rw [C03.key (by far) (by far) (by far)]; exact cSys) (by apply Far.apart; far) ht2
  have C34 := changed_two (by simp; omega) d4 d5 d3
  simp only [UInt64.reduceToNat] at C34
  have C04 := C03.trans C34
  have sp4 : s4.stackSp.toNat = s3.stackSp.toNat - 200 := by
    rw [d4]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  -- the tokens
  obtain ⟨_, s5, ht3, k5⟩ := bind_ok k4
  have kT : key s4 (tokProg + 8) = key s (tokProg + 8) := C04.key (by far) (by far) (by far)
  obtain ⟨TM, -, e5, h5⟩ := tokenTransferCheckedSigned_ok (s := s4) (P := fun _ _ _ => True) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by simp only [UInt64.toNat_add]; simp; omega, by simp only [UInt64.toNat_add]; simp; omega⟩
    (by rw [C04.1]; exact hT) kT.symm.symm (by apply Far.apart; far)
    ⟨by rw [C04.read (by far) (by far) (by far)]; exact hmax.1, by rw [C04.read (by far) (by far) (by far)]; exact hmax.2⟩
    (fun _ _ => trivial) ht3
  obtain ⟨-, -, -, -, v1, -, v2, -, vF⟩ := TM
  have C45 := changed_two (s := s4) (t := s5) (k := 448) (by simp; omega) e5 h5
    (fun x hx o1 o2 => vF x hx o1 o2)
  simp only [UInt64.reduceToNat] at C45
  have C05 := C04.trans C45
  have sp5 : s5.stackSp.toNat = s4.stackSp.toNat - 448 := by
    rw [e5]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  -- the count of sold tokens
  simp only [AccountView.writeDataU64, ABI.accDataOffset, Program.oSold, UInt64.reduceAdd, rawStoreU64,
    SvmStep.ok.injEq] at k5
  obtain ⟨-, rfl⟩ := k5
  have sp3' := C03.2.2.1
  have sp4' := C04.2.2.1
  have sp5' := C05.2.2.1
  generalize s.readU64 (offer + 240) + s.readU64 (ix + 8) = v
  -- the last write, as a change to one field
  have oB : (offer + 240).toNat = offer.toNat + 240 := by simp only [UInt64.toNat_add]; simp; omega
  have wr : ∀ r : UInt64, Far r (offer + 240) → (s5.writeU64 (offer + 240) v).readU64 r = s5.readU64 r := by
    intro r hr
    obtain ⟨hd, ha, hb⟩ := hr.apart
    exact readU64_writeU64_disjoint _ _ _ _ hd.symm hb ha
  have C5w : Changed s5 (s5.writeU64 (offer + 240) v) s5.stackSp.toNat [offer + 240] := by
    refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun x _ ho => ?_⟩
    exact mem_writeU64_outside _ _ _ _ (by rw [UInt64.le_iff_toNat_le, oB]; simp; omega) (ho _ (by simp))
  have Cfin := C05.trans C5w
  have r0 := fun r (h1 : s.stackSp.toNat ≤ r.toNat) (h2 : r.toNat + 8 < 2 ^ 64) => C0.read (r := r) h1 h2 (by simp)
  have eB5 : (s5.writeU64 (offer + 240) v).readU64 (buyer + 72) = s5.readU64 (buyer + 72) := wr _ (by far)
  have eB4 : s5.readU64 (buyer + 72) = s4.readU64 (buyer + 72) := C45.read (by far) (by far) (by far)
  have eB2 : s2.readU64 (buyer + 72) = s.readU64 (buyer + 72) := r0 _ (by far) (by far)
  have eS5 : (s5.writeU64 (offer + 240) v).readU64 (seller + 72) = s5.readU64 (seller + 72) := wr _ (by far)
  have eS4 : s5.readU64 (seller + 72) = s4.readU64 (seller + 72) := C45.read (by far) (by far) (by far)
  have eS3 : s4.readU64 (seller + 72) = s3.readU64 (seller + 72) := C34.read (by far) (by far) (by far)
  have eS2 : s2.readU64 (seller + 72) = s.readU64 (seller + 72) := r0 _ (by far) (by far)
  have eF5 : (s5.writeU64 (offer + 240) v).readU64 (feeBox + 72) = s5.readU64 (feeBox + 72) := wr _ (by far)
  have eF4 : s5.readU64 (feeBox + 72) = s4.readU64 (feeBox + 72) := C45.read (by far) (by far) (by far)
  have eF3 : s3.readU64 (feeBox + 72) = s2.readU64 (feeBox + 72) := C23.read (by far) (by far) (by far)
  have eF2 : s2.readU64 (feeBox + 72) = s.readU64 (feeBox + 72) := r0 _ (by far) (by far)
  have eV5 : (s5.writeU64 (offer + 240) v).readU64 (vault + 152) = s5.readU64 (vault + 152) := wr _ (by far)
  have eV4 : s4.readU64 (vault + 152) = s.readU64 (vault + 152) := C04.read (by far) (by far) (by far)
  have eT5 : (s5.writeU64 (offer + 240) v).readU64 (buyerTok + 152) = s5.readU64 (buyerTok + 152) := wr _ (by far)
  have eT4 : s4.readU64 (buyerTok + 152) = s.readU64 (buyerTok + 152) := C04.read (by far) (by far) (by far)
  refine ⟨hChk, c, hQ, ?_, ?_, ?_, ?_, ?_, readU64_writeU64_same _ _ _, fun x hx ho => ?_⟩
  · rw [eB5, eB4, d1, b1, eB2, hfv]
  · rw [eS5, eS4, eS3, b2, eS2]
  · rw [eF5, eF4, d2, eF3, eF2, hfv]
  · rw [eV5, v1, eV4]
  · rw [eT5, v2, eT4]
  · refine Cfin.2.2.2 x (by omega) (fun a ha => ho a ?_)
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.nil_append, or_assoc] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `next` only reads: it leaves the state as it was. -/
theorem next_state {acc p : AccountView} {s s' : SvmState} (h : Program.next acc s = .ok p s') : s' = s := by
  unfold Program.next at h
  obtain ⟨w, e⟩ := nextCursor_eq acc s
  obtain ⟨a, s1, h1, k1⟩ := bind_ok h
  rw [e] at h1
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  unfold AccountView.requireNonDup at h2
  simp only [rawLoadU8_bind] at h2
  have e2 := (require_ok h2).2
  subst e2
  exact (pure_ok k2).2

/-- `take` reads its ten accounts in order, then runs `takeWith` on them in the same state. -/
theorem take_accounts {a0 : AccountView} {progId ix : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (h : Program.take a0 progId ix ixLen s = .ok u s') :
    ixLen = 24 ∧ ∃ offer seller auth mint vault buyerTok feeBox tokProg sysProg : AccountView,
      Program.takeWith a0 offer seller auth mint vault buyerTok feeBox tokProg sysProg progId ix s = .ok u s' := by
  unfold Program.take at h
  simp only [require_bind, ite_err_eq_ok, beq_iff_eq] at h
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, ?_⟩
  obtain ⟨w1, s1, n1, h⟩ := bind_ok h; cases next_state n1
  obtain ⟨w2, s2, n2, h⟩ := bind_ok h; cases next_state n2
  obtain ⟨w3, s3, n3, h⟩ := bind_ok h; cases next_state n3
  obtain ⟨w4, s4, n4, h⟩ := bind_ok h; cases next_state n4
  obtain ⟨w5, s5, n5, h⟩ := bind_ok h; cases next_state n5
  obtain ⟨w6, s6, n6, h⟩ := bind_ok h; cases next_state n6
  obtain ⟨w7, s7, n7, h⟩ := bind_ok h; cases next_state n7
  obtain ⟨w8, s8, n8, h⟩ := bind_ok h; cases next_state n8
  obtain ⟨w9, s9, n9, h⟩ := bind_ok h; cases next_state n9
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, h⟩

end Link
