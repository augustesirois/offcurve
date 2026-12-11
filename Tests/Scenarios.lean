import Otc.Model

/-!
# Scenarios on the model

Concrete runs, checked with `#guard` when the project builds: a failing check fails the build.
Wallets: 0 = seller, 1 = buyer, 2 = someone else, 9 = the fee wallet. Mint 7 is the memecoin.
-/

namespace Otc.Tests

/-- A 0.5% fee. -/
def cfg : Config := ⟨50, 9, by decide⟩

def sol (n : Nat) : Nat := n * 1000000000

def start : State where
  tok w m := if m = 7 ∧ (w = 0 ∨ w = 1 ∨ w = 2) then some (if w = 0 then 1000000 else 0) else none
  sol w := if w = 0 then sol 10 else if w = 1 then sol 5 else if w = 2 then sol 1 else 0
  offer _ := none
  feeBox := 0
  now := 1000

def ok? : Except Failure State → Bool
  | .ok _ => true
  | .error _ => false

def err? (e : Failure) : Except Failure State → Bool
  | .ok _ => false
  | .error e' => e == e'

def get (r : Except Failure State) : State :=
  match r with
  | .ok s => s
  | .error _ => start

def offerOf (s : State) (i : Nat) : Offer :=
  (s.offer i).getD ⟨0, 0, 1, 0, 0, 0, 0, none, none, 0⟩

/-! ## Make, take part, take the rest -/

/-- The seller offers 1,000,000 tokens for 2 SOL, expiring at t = 2000. -/
def s1 := get (make start 0 100 7 1000000 (sol 2) 3000000 (some 2000) none)

#guard s1.tok 0 7 == some 0
#guard s1.sol 0 == sol 10 - 3000000
#guard (s1.offer 100).map (·.vault) == some 1000000

/-- The buyer takes a quarter: 0.5 SOL to the seller, 0.0025 SOL fee. -/
def s2 := get (take cfg s1 1 100 7 250000 (sol 1))

#guard ok? (take cfg s1 1 100 7 250000 (sol 1))
#guard s2.tok 1 7 == some 250000
#guard s2.sol 1 == sol 5 - 500000000 - 2500000
#guard s2.sol 0 == sol 10 - 3000000 + 500000000
#guard s2.feeBox == 2500000

-- Wrong mint, too much, paying too little, the seller taking their own offer: all refused.
#guard err? .wrongMint (take cfg s1 1 100 8 250000 (sol 1))
#guard err? .tooMuch (take cfg s2 1 100 7 750001 (sol 5))
#guard err? .priceAboveMax (take cfg s1 1 100 7 250000 500000000)
#guard err? .sellerIsBuyer (take cfg s1 0 100 7 1 (sol 1))

/-- After the deadline nobody can take, and the seller can still cancel and gets back every unsold
token and the rent. -/
def s3 := get (tick s2 2000)

#guard err? .expired (take cfg s3 1 100 7 1 (sol 1))
#guard err? .notSeller (cancel s3 1 100)
#guard ok? (cancel s3 0 100)
#guard (get (cancel s3 0 100)).tok 0 7 == some 750000
#guard (get (cancel s3 0 100)).sol 0 == sol 10 + 500000000
#guard ((get (cancel s3 0 100)).offer 100).isNone

/-! ## Rounding: 3 tokens for 10 lamports -/

def r1 := get (make start 0 5 7 3 10 3000000 none none)

-- One token costs ⌈10/3⌉ = 4 lamports, never 3.
#guard cost (offerOf r1 5) 1 == 4
#guard cost (offerOf r1 5) 3 == 10
-- Buying the three one by one costs 12, more than 10 at once: splitting never helps the buyer.
#guard cost (offerOf r1 5) 1 * 3 ≥ cost (offerOf r1 5) 3

/-! ## A private offer -/

def p1 := get (make start 0 6 7 1000 (sol 1) 3000000 none (some 2))

#guard err? .notTaker (take cfg p1 1 6 7 1000 (sol 2))
#guard ok? (take cfg p1 2 6 7 100 (sol 1))

/-! ## The rent rule

A take that would leave the buyer with a few lamports, below the rent minimum, fails; leaving 0 is fine.
Taking all 1,000,000 tokens costs 2 SOL plus a 0.01 SOL fee. -/

#guard err? .rent (take cfg (setSol s1 1 (2010000000 + 100)) 1 100 7 1000000 (sol 3))
#guard ok? (take cfg (setSol s1 1 2010000000) 1 100 7 1000000 (sol 3))

/-! ## The fee box pays only the fee wallet -/

def f1 := get (sweep cfg s2 s2.feeBox)

-- 0.0025 SOL is above the rent minimum, so the empty fee wallet can receive it.
#guard f1.sol 9 == 2500000
#guard f1.feeBox == 0

-- A sweep can take part of the fee box, but never more than it holds above its rent.
#guard (get (sweep cfg s2 1000000)).feeBox == 1500000
#guard err? .rent (sweep cfg s2 (s2.feeBox + 1))
-- An empty fee wallet can't receive less than the rent minimum.
#guard err? .rent (sweep cfg s2 1000)

end Otc.Tests
