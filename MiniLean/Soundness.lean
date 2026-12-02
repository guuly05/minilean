import MiniLean.Core

namespace MiniLean

/-! Atomic proposition IDs are interpreted by an explicit valuation, allowing
the semantics to model arbitrary propositional assignments. -/
def Formula.denote (valuation : Nat → Prop) : Formula → Prop
  | .atom id => valuation id
  | .falsum => False
  | .imp p q => p.denote valuation → q.denote valuation
  | .and p q => p.denote valuation ∧ q.denote valuation
  | .or p q => p.denote valuation ∨ q.denote valuation

theorem Formula.denote_neg (valuation : Nat → Prop) (p : Formula) :
    p.neg.denote valuation ↔ ¬ p.denote valuation := by
  rfl

theorem Formula.denote_iff (valuation : Nat → Prop) (p q : Formula) :
    (p.iff q).denote valuation ↔
      (p.denote valuation → q.denote valuation) ∧
      (q.denote valuation → p.denote valuation) := by
  rfl

end MiniLean
