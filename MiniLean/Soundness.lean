import MiniLean.Core

namespace MiniLean

def Formula.denote : Formula → Prop
  | .atom _ => True
  | .falsum => False
  | .imp p q => p.denote → q.denote
  | .and p q => p.denote ∧ q.denote
  | .or p q => p.denote ∨ q.denote

 theorem Formula.denote_neg (p : Formula) : p.neg.denote ↔ ¬ p.denote := by
  rfl

theorem Formula.denote_iff (p q : Formula) :
    (p.iff q).denote ↔ (p.denote → q.denote) ∧ (q.denote → p.denote) := by
  rfl

end MiniLean
