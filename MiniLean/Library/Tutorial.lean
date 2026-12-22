import MiniLean.Library.FiniteSets
import MiniLean.Library.Relations
import MiniLean.Library.Arithmetic

/-! A small development combining paths, finite sets, and natural numbers. -/
namespace MiniLean.Library.Tutorial

open FiniteSet

/-- A chain of inclusions gives an inclusion between its endpoints. -/
theorem path_subset {α : Type} {a b : FiniteSet α} (h : Path Subset a b) : Subset a b :=
  Path.fold subset_refl (fun hab hbc => subset_trans hab hbc) h

/-- Adding a list of entries preserves membership and cannot reduce the entry count. -/
theorem union_grows {α : Type} (a b : FiniteSet α) :
    Subset a (union a b) ∧ Natural.Le a.entryCount (union a b).entryCount :=
  ⟨subset_union_left a b, entryCount_le_union_left a b⟩

/-- Two successive unions form a path of inclusions. -/
theorem nested_union {α : Type} (a b c : FiniteSet α) : Subset a (union (union a b) c) := by
  apply path_subset
  exact Path.step (subset_union_left a b) (.step (subset_union_left (union a b) c) (.refl _))

/-- Reassociate a sum, then commute its inner operands. -/
def rearrange (a b c : ArithExpr) : ArithProof :=
  .trans (.addAssoc a b c) (.addCongr (.refl a) (.addComm b c))

theorem rearrange_checked (a b c : ArithExpr) :
    checkArithmetic (.equal (.add (.add a b) c) (.add a (.add c b))) (rearrange a b c) = true := by
  simp [checkArithmetic, rearrange, ArithProof.infer]

theorem rearrange_valid (env : Nat → Natural) (a b c : ArithExpr) :
    (ArithProp.equal (.add (.add a b) c) (.add a (.add c b))).denote env :=
  checkArithmetic_sound env _ _ (rearrange_checked a b c)

#guard checkArithmetic (.equal (.var 0) (.var 1)) (.refl (.var 0)) == false

end MiniLean.Library.Tutorial
