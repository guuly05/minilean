import MiniLean.Library.Natural

/-! Lists with lengths in the library's natural numbers. -/
namespace MiniLean.Library

def listLength : List α → Natural
  | [] => .zero
  | _ :: xs => .succ (listLength xs)

theorem listLength_append (xs ys : List α) :
    listLength (xs ++ ys) = Natural.add (listLength xs) (listLength ys) := by
  induction xs with
  | nil => exact (Natural.zero_add _).symm
  | cons x xs ih =>
      change Natural.succ (listLength (xs ++ ys)) = Natural.add (.succ (listLength xs)) (listLength ys)
      rw [ih, Natural.succ_add]

theorem listLength_map (f : α → β) (xs : List α) : listLength (xs.map f) = listLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Natural.succ ih

theorem listLength_reverse (xs : List α) : listLength xs.reverse = listLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, listLength_append, ih]
      change Natural.add (listLength xs) (.succ .zero) = .succ (listLength xs)
      rfl

theorem member_append {x : α} {xs ys : List α} : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys :=
  List.mem_append

end MiniLean.Library
