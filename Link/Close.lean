import Kit
import Link.System
import Program

/-!
# The token program's `CloseAccount`, as a property of the call handler

`cancel` closes the vault with the token program's `CloseAccount` (instruction 9, accounts
`[account, destination, owner]`). lean-solana-kit has no spec for it; `CloseAccountSpec` is that assumption,
in the style of `Kit.TransferCheckedSpec`: for a call to the token program `K` with data starting `[9]` and
account infos `[vault, dest, owner, ...]`, when the handler lets it succeed,

* both `vault` and `dest` were passed writable, and `dest`'s balance plus the vault's does not overflow;
* `dest`'s lamports rise by exactly the vault's, and the vault's lamports become 0;
* nothing else changes but the vault's own owner, lamports, data length and data, and the data-length slot of
  its account info: the token program may wipe or reassign the closed vault, nothing more.

The real program also requires the owner's signature and an empty (non-native) account; a handler meeting this
spec may refuse more than it describes, never less. Closing into the vault itself is not described: `cancel`
never does it, since it refuses a repeated account.
-/

namespace Link

open LeanSVM LeanSVM.CPI Kit

/-- The bytes a `CloseAccount` may change in the closed account: its owner, its lamports and data length, its
data, and the data-length slot of its account info. -/
def VaultArea (v : CpiAccountInfo) (x : UInt64) : Prop :=
  x - v.ownerPtr < 32 ∨ x - v.lamportsPtr < 16 ∨ x - v.dataPtr < v.dataLen ∨ x - (v.infoPtr + 16) < 8

def CloseAccountSpec (h : Mem → CpiInvocation → UInt64 × Mem) (K : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ mem inv vault dest auth rest, key { mem := mem } inv.progKeyPtr = K → 1 ≤ inv.dataLen →
    mem inv.dataPtr = 9 → inv.infos = vault :: dest :: auth :: rest → (h mem inv).1 = 0 →
    vault.isWritable = true ∧ dest.isWritable = true ∧
    (rd mem dest.lamportsPtr).toNat + (rd mem vault.lamportsPtr).toNat < 2 ^ 64 ∧
    rd (h mem inv).2 vault.lamportsPtr = 0 ∧
    rd (h mem inv).2 dest.lamportsPtr = rd mem dest.lamportsPtr + rd mem vault.lamportsPtr ∧
    ∀ x, Outside x dest.lamportsPtr → ¬ VaultArea vault x → (h mem inv).2 x = mem x

/-- A `CloseAccount` that succeeds through `sysInvokeSignedC`, under the spec. -/
theorem sysInvokeSignedC_close {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    {inv : CpiInvocation} {vault dest auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hC : CloseAccountSpec s.cpiHandler K)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = K) (hlen : 1 ≤ inv.dataLen) (hop : s.mem inv.dataPtr = 9)
    (hinfos : inv.infos = vault :: dest :: auth :: rest)
    (hap : Apart vault.lamportsPtr dest.lamportsPtr) :
    s'.readU64 vault.lamportsPtr = 0 ∧
    (s'.readU64 dest.lamportsPtr).toNat = (s.readU64 dest.lamportsPtr).toNat + (s.readU64 vault.lamportsPtr).toNat ∧
    (∀ x, Outside x dest.lamportsPtr → ¬ VaultArea vault x → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨hd, ha, hb⟩ := hap
  obtain ⟨h0, hs'⟩ := sysInvoke_ran h
  rw [← hinv] at h0 hs'
  obtain ⟨hwv, hwd, hov, hv0, hdv, hfr⟩ := hC s.mem inv vault dest auth rest hprog hlen hop hinfos h0
  subst hs'
  generalize hp : (s.cpiHandler s.mem inv).2 = m' at hv0 hdv hfr ⊢
  have hs : ({ mem := s.mem } : SvmState).readU64 = s.readU64 := rfl
  simp only [rd, hs] at hov hv0 hdv
  have hvIn : vault ∈ inv.infos := by rw [hinfos]; simp
  have hdIn : dest ∈ inv.infos := by rw [hinfos]; simp
  have rdV : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
      vault.lamportsPtr = ({ mem := m' } : SvmState).readU64 vault.lamportsPtr :=
    readU64_congr fun k hk => by simp [writable_lamports hvIn hwv hk]
  have rdD : ({ s with mem := fun a => if cpiAddrWritable m' inv.infos a then m' a else s.mem a } : SvmState).readU64
      dest.lamportsPtr = ({ mem := m' } : SvmState).readU64 dest.lamportsPtr :=
    readU64_congr fun k hk => by simp [writable_lamports hdIn hwd hk]
  rw [rdV, rdD, hv0, hdv, add_toNat hov]
  refine ⟨rfl, rfl, fun x hx1 hx2 => ?_, rfl, rfl⟩
  show (if cpiAddrWritable m' inv.infos x then m' x else s.mem x) = s.mem x
  split
  · exact hfr x hx1 hx2
  · rfl

theorem not_band {x b k : UInt64} (hc : k.toNat + 8 ≤ 352) (hb : b.toNat + 352 < 2 ^ 64)
    (hx : x.toNat < b.toNat ∨ b.toNat + 352 ≤ x.toNat) : ¬ x - (b + k) < 8 := by
  intro h
  have e : (b + k).toNat = b.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub, e] at this
  simp only [UInt64.reduceToNat] at this
  have hxl : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have h2 : 18446744073709551616 - (b.toNat + k.toNat) + x.toNat =
      x.toNat + (18446744073709551616 - (b.toNat + k.toNat)) := Nat.add_comm _ _
  rcases hx with hx | hx
  · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  · rw [show 18446744073709551616 - (b.toNat + k.toNat) + x.toNat =
        (x.toNat - (b.toNat + k.toNat)) + 18446744073709551616 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    omega

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
/-- `closeVaultSigned`, under `CloseAccountSpec`: the vault's lamports all went to `dest`, and nothing changed
but `dest`'s balance, the vault's owner, balance, data length and data, and the helper's 352 bytes of stack. -/
theorem closeVaultSigned_ok {tokProg vault dest auth : AccountView} {offerKey : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 352 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tokProg) (hv : AboveStack s.stackSp vault) (hdst : AboveStack s.stackSp dest)
    (hau : AboveStack s.stackSp auth)
    (hC : CloseAccountSpec s.cpiHandler (key s (tokProg + 8)))
    (hap : Apart (vault + 72) (dest + 72))
    (h : Program.closeVaultSigned tokProg vault dest auth offerKey bump s = .ok u s') :
    s'.readU64 (vault + 72) = 0 ∧
    (s'.readU64 (dest + 72)).toNat = (s.readU64 (dest + 72)).toNat + (s.readU64 (vault + 72)).toNat ∧
    (∀ x : UInt64, x.toNat < (s.stackSp - 352).toNat ∨ s.stackSp.toNat ≤ x.toNat →
      Outside x (dest + 72) →
      ¬ (x - (vault + 40) < 32 ∨ x - (vault + 72) < 16 ∨ x - (vault + 88) < s.readU64 (vault + 80)) →
      s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp - 352 ∧ s'.cpiHandler = s.cpiHandler := by
  have hbN : (s.stackSp - 352).toNat + 352 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 352).toNat + 352 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 352).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 352).toNat ∨ (s.stackSp - 352).toNat + 352 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hv80, hv80'⟩ := fact _ hv 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hau 80 (by decide)
  have xv1 := hx _ hv 1 (by decide); have xv2 := hx _ hv 2 (by decide); have xv3 := hx _ hv 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  have xa1 := hx _ hau 1 (by decide); have xa2 := hx _ hau 2 (by decide); have xa3 := hx _ hau 3 (by decide)
  unfold Program.closeVaultSigned writeMeta writeAccountInfo writeInstruction storeU64 storeU8 storeU32 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  generalize hb : s.stackSp - 352 = b at *
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hq, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, rd_w32_above, m_w64_out, m_w8_out, m_w32_out,
         readU64_setStackSp] at hq
       subst hq)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 88) 3 (b + 320) 1 t = .ok 0 s1 :=
    ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8,
    cpiHandler_writeU32]
  have tS : t.stackSp = b := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have F : ∀ c v : UInt64, t.readU64 (b + c) = v → memReadU64 t.mem (b + c) = v := fun _ _ e => e
  have r0 : t.readU64 (b + 0) = tokProg + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [UInt64.add_zero] at r0
  have r24 : t.readU64 (b + 24) = b + 256 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r32 : t.readU64 (b + 32) = 1 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r96 : t.readU64 (b + 96) = vault + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r104 : t.readU64 (b + 104) = s.readU64 (vault + 80) := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r112 : t.readU64 (b + 112) = vault + 88 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r120 : t.readU64 (b + 120) = vault + 40 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r152 : t.readU64 (b + 152) = dest + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m256 : t.mem (b + 256) = 9 := by
    rw [ht]; simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2,
      m_w32_b3, mem_writeU8_self]
  have hC' : CloseAccountSpec t.cpiHandler (key t (memReadU64 t.mem b)) := by
    rw [tH, show memReadU64 t.mem b = t.readU64 b from rfl, r0]
    have : key t (tokProg + 8) = key s (tokProg + 8) := by
      unfold key
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [frame_word frT (by have := htp.add 8 (by decide); omega),
      frame_word frT (by have := htp.add 16 (by decide); omega),
      frame_word frT (by have := htp.add 24 (by decide); omega),
      frame_word frT (by have := htp.add 32 (by decide); omega)]
    rw [this]; exact hC
  have tv : t.readU64 (vault + 72) = s.readU64 (vault + 72) := frame_word frT (by have := hv.add 72 (by decide); omega)
  have td : t.readU64 (dest + 72) = s.readU64 (dest + 72) := frame_word frT (by have := hdst.add 72 (by decide); omega)
  have e96 : b + 88 + 8 = b + 96 := by rw [UInt64.add_assoc]; rfl
  have e104 : b + 88 + 16 = b + 104 := by rw [UInt64.add_assoc]; rfl
  have e112 : b + 88 + 24 = b + 112 := by rw [UInt64.add_assoc]; rfl
  have e120 : b + 88 + 32 = b + 120 := by rw [UInt64.add_assoc]; rfl
  have e152 : b + 88 + 56 + 8 = b + 152 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  obtain ⟨q1, q2, q3, q4, q5⟩ := sysInvokeSignedC_close hC' heq rfl rfl
    (by show 1 ≤ memReadU64 t.mem (b + 32); rw [F _ _ r32]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 9; rw [F _ _ r24]; exact m256)
    rfl
    (by show Apart (memReadU64 t.mem (b + 88 + 8)) (memReadU64 t.mem (b + 88 + 56 + 8))
        rw [e96, e152, F _ _ r96, F _ _ r152]; exact hap)
  simp only [VaultArea, e96, e104, e112, e120, e152, F _ _ r96, F _ _ r104, F _ _ r112, F _ _ r120,
    F _ _ r152] at q1 q2 q3
  rw [tv, td] at q2
  refine ⟨q1, q2, fun x hx o1 o2 => ?_, by rw [q4, tS], by rw [q5, tH]⟩
  have hx' : x.toNat < b.toNat ∨ b.toNat + 352 ≤ x.toNat := by omega
  rw [q3 x o1 (by
    rintro (c | c | c | c)
    · exact o2 (Or.inl c)
    · exact o2 (Or.inr (Or.inl c))
    · exact o2 (Or.inr (Or.inr c))
    · exact not_band (k := 104) (by decide) (by omega) hx' c)]
  exact frT x hx

end Link
