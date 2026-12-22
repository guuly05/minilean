/-! Reusable relations and finite paths. -/
namespace MiniLean.Library

abbrev Relation (α : Type) := α → α → Prop

def Reflexive (r : Relation α) : Prop := ∀ a, r a a
def Symmetric (r : Relation α) : Prop := ∀ {a b}, r a b → r b a
def Transitive (r : Relation α) : Prop := ∀ {a b c}, r a b → r b c → r a c

/-- A finite sequence of steps in a relation, including the empty path. -/
inductive Path (r : Relation α) : α → α → Prop where
  | refl (a) : Path r a a
  | step : r a b → Path r b c → Path r a c

theorem Path.trans {r : Relation α} {a b c : α} (hab : Path r a b) (hbc : Path r b c) :
    Path r a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact .step h (ih hbc)

theorem Path.map {r : Relation α} {s : Relation β} (f : α → β)
    (preserves : ∀ {a b}, r a b → s (f a) (f b)) {a b : α} (h : Path r a b) :
    Path s (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (preserves h) ih

theorem Path.fold {r : Relation α} {a b : α} (reflexive : Reflexive r)
    (transitive : Transitive r) (h : Path r a b) : r a b := by
  induction h with
  | refl => exact reflexive _
  | step h _ ih => exact transitive h ih

end MiniLean.Library
