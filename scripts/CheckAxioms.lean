import Otc
import Program
import Link

/-!
Fails unless every declaration in the `Otc`, `Program` and `Link` namespaces depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). A `sorry` shows up as the axiom `sorryAx`, so a passing
run also means there is no `sorry`. `native_decide` shows up as an axiom too (`Lean.ofReduceBool`).
-/

open Lean Elab Command in
elab "#check_axioms" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut bad := #[]
  let mut n : Nat := 0
  for (name, _) in env.constants.toList do
    if ((`Otc).isPrefixOf name || (`Program).isPrefixOf name || (`Link).isPrefixOf name) && !name.isInternal then
      n := n + 1
      let axs ← liftCoreM (Lean.collectAxioms name)
      for a in axs do
        unless allowed.contains a do bad := bad.push (name, a)
  if bad.isEmpty then
    logInfo m!"{n} declarations checked: only propext, Classical.choice, Quot.sound"
  else
    throwError m!"non-standard axioms: {bad.toList}"

#check_axioms
