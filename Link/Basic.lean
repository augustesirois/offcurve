import Program

/-! Facts about the program's small helpers, shared by the proofs in `Link/`. -/

namespace Link

open LeanSVM Kit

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

end Link
