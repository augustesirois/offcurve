import Lean

/-! # `peel`: step through an instruction's checks

For `h : (if c then .error e else rest) = .ok s'`, `peel h as hc` closes the failing branch and leaves
`h : rest = .ok s'` with `hc : ¬ c`, or `hc : x` when `c` is `¬ x`. (`split` does the same, but the
`simp` call inside it is slow on the large states here.) -/

open Lean Elab Tactic Meta in
elab "peel " h:ident " as " hc:ident : tactic => withMainContext do
  let hyp ← getLocalDeclFromUserName h.getId
  let ty := (← instantiateMVars hyp.type).consumeMData
  let some (_, lhs, _) := ty.eq? | throwError "peel: {h} is not an equation"
  let lhs := lhs.consumeMData
  unless lhs.isAppOfArity ``ite 5 do throwError "peel: {h} does not start with an `if`"
  let c := lhs.getArg! 1
  if c.isAppOfArity ``Not 1 then
    let x ← Term.exprToSyntax c.appArg!
    evalTactic (← `(tactic| (
      by_cases $hc:ident : $x
      case neg => rw [ite_eq_left_of_eq_true _ _ (eq_true $hc:ident)] at $h:ident; cases $h:ident
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro $hc:ident))] at $h:ident)))
  else
    let x ← Term.exprToSyntax c
    evalTactic (← `(tactic| (
      by_cases $hc:ident : $x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true $hc:ident)] at $h:ident; cases $h:ident
      rw [ite_eq_right_of_eq_false _ _ (eq_false $hc:ident)] at $h:ident)))
