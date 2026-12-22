import MiniLean.Library.Lists

/-! Finite sets represented by lists, with equality expressed by membership. -/
namespace MiniLean.Library

structure FiniteSet (α : Type) where
  elements : List α
  deriving Repr

namespace FiniteSet

instance : Membership α (FiniteSet α) := ⟨fun s x => x ∈ s.elements⟩

def empty : FiniteSet α := ⟨[]⟩
def singleton (a : α) : FiniteSet α := ⟨[a]⟩
def union (a b : FiniteSet α) : FiniteSet α := ⟨a.elements ++ b.elements⟩
def insert (x : α) (s : FiniteSet α) : FiniteSet α := ⟨x :: s.elements⟩
def intersection [DecidableEq α] (a b : FiniteSet α) : FiniteSet α :=
  ⟨a.elements.filter (fun x => x ∈ b.elements)⟩

/-- Extensional equality ignores ordering and duplicate elements. -/
def Equivalent (a b : FiniteSet α) : Prop := ∀ x, x ∈ a ↔ x ∈ b
def Subset (a b : FiniteSet α) : Prop := ∀ {x}, x ∈ a → x ∈ b

theorem mem_union {x : α} {a b : FiniteSet α} : x ∈ union a b ↔ x ∈ a ∨ x ∈ b :=
  List.mem_append

theorem mem_intersection [DecidableEq α] {x : α} {a b : FiniteSet α} :
    x ∈ intersection a b ↔ x ∈ a ∧ x ∈ b := by
  change x ∈ a.elements.filter (fun y => y ∈ b.elements) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]
  rfl

theorem union_comm (a b : FiniteSet α) : Equivalent (union a b) (union b a) := by
  intro x
  rw [mem_union, mem_union]
  exact Or.comm

theorem union_assoc (a b c : FiniteSet α) : Equivalent (union (union a b) c) (union a (union b c)) := by
  intro x
  simp only [mem_union]
  exact or_assoc

theorem subset_trans {a b c : FiniteSet α} (hab : Subset a b) (hbc : Subset b c) : Subset a c :=
  fun h => hbc (hab h)

theorem subset_refl (a : FiniteSet α) : Subset a a := fun h => h

theorem subset_union_left (a b : FiniteSet α) : Subset a (union a b) :=
  fun h => mem_union.mpr (Or.inl h)

/-- Count stored entries, including duplicates. -/
def entryCount (a : FiniteSet α) : Natural := listLength a.elements

theorem entryCount_union (a b : FiniteSet α) :
    (union a b).entryCount = Natural.add a.entryCount b.entryCount :=
  listLength_append _ _

theorem entryCount_le_union_left (a b : FiniteSet α) :
    Natural.Le a.entryCount (union a b).entryCount := by
  rw [entryCount_union]
  exact Natural.le_add_right _ _

end FiniteSet
end MiniLean.Library
