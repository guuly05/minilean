import MiniLean.Checker

namespace MiniLean

/-- Successful executable inference produces a declarative derivation. -/
theorem inferDetailed_sound (valuation : Nat → Prop) (ctx : Context)
    (proof : Proof) (goal : Formula)
    (inferred : inferDetailed ctx proof = .ok goal) :
    Context.denote valuation ctx → goal.denote valuation := by
  exact (inferDetailed_hasType ctx proof goal inferred).sound

/-- A proof accepted for a closed goal denotes a Lean proof of that goal. -/
theorem check_sound (valuation : Nat → Prop) (goal : Formula) (proof : Proof)
    (accepted : check goal proof = true) : goal.denote valuation := by
  unfold check at accepted
  cases hinfer : inferDetailed [] proof with
  | error err => simp [hinfer] at accepted
  | ok actual =>
      simp only [hinfer] at accepted
      have hgoal : actual = goal := of_decide_eq_true accepted
      subst goal
      exact inferDetailed_sound valuation [] proof actual hinfer (by
        intro p hp
        cases hp)

private def p : Formula := .atom 0

example : Formula.denote (fun _ => False) (.imp p p) := by
  apply check_sound (fun _ => False) (.imp p p) (.impIntro p (.hypothesis p))
  rfl

end MiniLean
