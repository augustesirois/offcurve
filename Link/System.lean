import Kit

/-!
# The System program's `Transfer`, as a property of the call handler

lean-solana-kit describes the token program's `TransferChecked` (`Kit.TransferCheckedSpec`) but not the System
program's `Transfer`, which `take` uses to pay the seller and the fee box. `SystemTransferSpec` is that
assumption, in the same style: for a call to the System program (id all zero) with data `[2, 0, 0, 0, amount]`
and account infos `[from, to, ...]`, when the handler lets it succeed,

* both accounts were passed writable, `from` held at least the amount, and `to`'s balance does not overflow;
* its only effect is to take the amount from `from`'s lamports and add it to `to`'s.

The real System program also requires `from` to have signed and to hold no data; a handler meeting this spec may
refuse more than it describes, never less. A transfer from an account to itself is not described (this spec asks
`to`'s balance to rise): `take` never makes one, since it refuses a repeated account.

`systemTransfer_ok` follows lean-svm's `systemTransfer` byte by byte: under the spec, exactly `amount` moved, and
nothing changed but the two balances and the helper's 200 bytes of stack.
-/

namespace Link

open LeanSVM LeanSVM.CPI Kit

def SystemTransferSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv src dst rest, key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) → 12 ≤ inv.dataLen →
    mem inv.dataPtr = 2 → mem (inv.dataPtr + 1) = 0 → mem (inv.dataPtr + 2) = 0 → mem (inv.dataPtr + 3) = 0 →
    inv.infos = src :: dst :: rest → (h mem inv).1 = 0 →
    src.isWritable = true ∧ dst.isWritable = true ∧
    (rd mem (inv.dataPtr + 4)).toNat ≤ (rd mem src.lamportsPtr).toNat ∧
    (rd mem dst.lamportsPtr).toNat + (rd mem (inv.dataPtr + 4)).toNat < 2 ^ 64 ∧
    (h mem inv).2 = ((({ mem := mem } : SvmState).writeU64 src.lamportsPtr
        (rd mem src.lamportsPtr - rd mem (inv.dataPtr + 4))).writeU64 dst.lamportsPtr
        (rd mem dst.lamportsPtr + rd mem (inv.dataPtr + 4))).mem

theorem writable_lamports {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {k : UInt64}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hk : k < 8) :
    cpiAddrWritable m' infos (info.lamportsPtr + k) = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have e : info.lamportsPtr + k - info.lamportsPtr = k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp [hw, e, hk]

/-- A `Transfer` that succeeds through `sysInvokeSignedC`, under the spec. -/
theorem sysInvokeSignedC_systemTransfer {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {inv : CpiInvocation} {src dst : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hS : SystemTransferSpec s.cpiHandler)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = (0, 0, 0, 0)) (hlen : 12 ≤ inv.dataLen)
    (hop : s.mem inv.dataPtr = 2) (hop1 : s.mem (inv.dataPtr + 1) = 0) (hop2 : s.mem (inv.dataPtr + 2) = 0)
    (hop3 : s.mem (inv.dataPtr + 3) = 0) (hinfos : inv.infos = src :: dst :: rest)
    (hap : Apart src.lamportsPtr dst.lamportsPtr) :
    (s'.readU64 src.lamportsPtr).toNat = (s.readU64 src.lamportsPtr).toNat - (s.readU64 (inv.dataPtr + 4)).toNat ∧
    (s.readU64 (inv.dataPtr + 4)).toNat ≤ (s.readU64 src.lamportsPtr).toNat ∧
    (s'.readU64 dst.lamportsPtr).toNat = (s.readU64 dst.lamportsPtr).toNat + (s.readU64 (inv.dataPtr + 4)).toNat ∧
    (∀ x, Outside x src.lamportsPtr → Outside x dst.lamportsPtr → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨hd, ha, hb⟩ := hap
  obtain ⟨h0, hs'⟩ := sysInvoke_ran h
  rw [← hinv] at h0 hs'
  obtain ⟨hws, hwd, hle, hov, hm'⟩ := hS s.mem inv src dst rest hprog hlen hop hop1 hop2 hop3 hinfos h0
  subst hs'
  generalize hp : (s.cpiHandler s.mem inv).2 = m' at hm' ⊢
  have hs : ({ mem := s.mem } : SvmState).readU64 = s.readU64 := rfl
  simp only [rd, hs] at hle hov hm'
  have hsrcIn : src ∈ inv.infos := by rw [hinfos]; simp
  have hdstIn : dst ∈ inv.infos := by rw [hinfos]; simp
  have rdSrc : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
      src.lamportsPtr = ({ mem := m' } : SvmState).readU64 src.lamportsPtr :=
    readU64_congr fun k hk => by simp [writable_lamports hsrcIn hws hk]
  have rdDst : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
      dst.lamportsPtr = ({ mem := m' } : SvmState).readU64 dst.lamportsPtr :=
    readU64_congr fun k hk => by simp [writable_lamports hdstIn hwd hk]
  have vSrc : ({ mem := m' } : SvmState).readU64 src.lamportsPtr =
      s.readU64 src.lamportsPtr - s.readU64 (inv.dataPtr + 4) := by
    rw [hm']
    exact (readU64_writeU64_disjoint _ _ _ _ hd.symm hb ha).trans (readU64_writeU64_same _ _ _)
  have vDst : ({ mem := m' } : SvmState).readU64 dst.lamportsPtr =
      s.readU64 dst.lamportsPtr + s.readU64 (inv.dataPtr + 4) := by
    rw [hm']; exact readU64_writeU64_same _ _ _
  rw [rdSrc, rdDst, vSrc, vDst, sub_toNat hle, add_toNat hov]
  refine ⟨rfl, hle, rfl, fun x hx1 hx2 => ?_, rfl, rfl⟩
  show (if cpiAddrWritable m' inv.infos x then m' x else s.mem x) = s.mem x
  split
  · rw [hm', mem_writeU64_outside _ _ _ _ hb hx2, mem_writeU64_outside _ _ _ _ ha hx1]
  · rfl

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- lean-svm's `systemTransfer` of `amt` lamports from `src` to `dst`, under `SystemTransferSpec`: exactly `amt`
moved, and nothing changed but the two balances and the helper's 200 bytes of stack. -/
theorem systemTransfer_ok {sys src dst : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 200 ≤ s.stackSp.toNat)
    (hsys : AboveStack s.stackSp sys) (hsrc : AboveStack s.stackSp src) (hdst : AboveStack s.stackSp dst)
    (hS : SystemTransferSpec s.cpiHandler) (hkey : key s (sys + 8) = (0, 0, 0, 0))
    (hap : Apart (src + 72) (dst + 72))
    (h : systemTransfer sys src dst amt s = .ok u s') :
    (s'.readU64 (src + 72)).toNat = (s.readU64 (src + 72)).toNat - amt.toNat ∧
    amt.toNat ≤ (s.readU64 (src + 72)).toNat ∧
    (s'.readU64 (dst + 72)).toNat = (s.readU64 (dst + 72)).toNat + amt.toNat ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 200).toNat ∨ s.stackSp.toNat ≤ x.toNat →
      Outside x (src + 72) → Outside x (dst + 72) → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler := by
  have hbN : (s.stackSp - 200).toNat + 200 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 200).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hsys; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 200).toNat ∨ (s.stackSp - 200).toNat + 200 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hs80, hs80'⟩ := fact _ hsrc 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  have xs1 := hx _ hsrc 1 (by decide); have xs2 := hx _ hsrc 2 (by decide); have xs3 := hx _ hsrc 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  unfold systemTransfer writeMeta writeAccountInfo writeInstruction storeU64 storeU8 storeU32 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  generalize hb : s.stackSp - 200 = b at h hbN hbR hs80 hs80' hd80 hd80' xs1 xs2 xs3 xd1 xd2 xd3 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, rd_w32_above, m_w64_out, m_w8_out, m_w32_out,
         readU64_setStackSp] at hv
       subst hv)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 72) 2 0 0 t = .ok 0 s1 :=
    ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8,
    cpiHandler_writeU32]
  have tS : t.stackSp = b := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  have r0 : t.readU64 (b + 0) = sys + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [UInt64.add_zero] at r0
  have r24 : t.readU64 (b + 24) = b + 184 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r32 : t.readU64 (b + 32) = 12 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r188 : t.readU64 (b + 188) = amt := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r80 : t.readU64 (b + 80) = src + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r136 : t.readU64 (b + 136) = dst + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m184 : t.mem (b + 184) = 2 ∧ t.mem (b + 185) = 0 ∧ t.mem (b + 186) = 0 ∧ t.mem (b + 187) = 0 := by
    rw [ht]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3];
       decide)
  have hinv : (decodeCpiInvocation t.mem b (b + 72) 2 0 0).infos =
      decodeCpiInfos t.mem (b + 72) 1 ++ decodeCpiInfos t.mem (b + 72 + 56) 1 := by
    simp [decodeCpiInvocation, decodeCpiInfos]
  simp only [decodeCpiInfos, List.singleton_append] at hinv
  have hS' : SystemTransferSpec t.cpiHandler := by rw [tH]; exact hS
  have tsrc : t.readU64 (src + 72) = s.readU64 (src + 72) := frame_word frT (by have := hsrc.add 72 (by decide); omega)
  have tdst : t.readU64 (dst + 72) = s.readU64 (dst + 72) := frame_word frT (by have := hdst.add 72 (by decide); omega)
  have e1 : b + 72 + 8 = b + 80 := by rw [UInt64.add_assoc]; rfl
  have e2 : b + 72 + 56 + 8 = b + 136 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sysInvokeSignedC_systemTransfer hS' heq rfl
    (by
      show key t (memReadU64 t.mem b) = _
      rw [show memReadU64 t.mem b = t.readU64 b from rfl, r0, ← hkey]; unfold key
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [frame_word frT (by have := hsys.add 8 (by decide); omega),
        frame_word frT (by have := hsys.add 16 (by decide); omega),
        frame_word frT (by have := hsys.add 24 (by decide); omega),
        frame_word frT (by have := hsys.add 32 (by decide); omega)])
    (by show 12 ≤ memReadU64 t.mem (b + 32); rw [F _ _ r32]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 2; rw [F _ _ r24]; exact m184.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 1) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m184.2.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 2) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m184.2.2.1)
    (by show t.mem (memReadU64 t.mem (b + 24) + 3) = 0; rw [F _ _ r24, UInt64.add_assoc]; exact m184.2.2.2)
    hinv
    (by show Apart (memReadU64 t.mem (b + 72 + 8)) (memReadU64 t.mem (b + 72 + 56 + 8))
        rw [e1, e2, F _ _ r80, F _ _ r136]; exact hap)
  simp only [decodeCpiInvocation, e1, e2] at q1 q2 q3 q4
  have eA : memReadU64 t.mem (b + 24) + 4 = b + 188 := by rw [F _ _ r24, UInt64.add_assoc]; rfl
  simp only [F _ _ r80, F _ _ r136, eA] at q1 q2 q3 q4
  rw [r188, tsrc] at q1 q2; rw [r188, tdst] at q3
  refine ⟨q1, q2, q3, fun x hx o1 o2 => ?_, by rw [q5, tS], by rw [q6, tH]⟩
  rw [q4 x o1 o2]; exact frT x hx

end Link
