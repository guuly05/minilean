/-! Natural numbers and arithmetic propositions for the MiniLean library. -/
namespace MiniLean.Library

inductive Natural where
  | zero
  | succ (n : Natural)
  deriving Repr, DecidableEq

namespace Natural

def add (a : Natural) : Natural → Natural
  | zero => a
  | succ b => succ (add a b)

inductive Le : Natural → Natural → Prop where
  | zero (b) : Le zero b
  | succ : Le a b → Le (Natural.succ a) (Natural.succ b)

theorem add_zero (a : Natural) : add a zero = a := rfl

theorem zero_add (a : Natural) : add zero a = a := by
  induction a with
  | zero => rfl
  | succ n ih => exact congrArg succ ih

theorem succ_add (a b : Natural) : add (succ a) b = succ (add a b) := by
  induction b with
  | zero => rfl
  | succ n ih => exact congrArg succ ih

theorem add_assoc (a b c : Natural) : add (add a b) c = add a (add b c) := by
  induction c with
  | zero => rfl
  | succ n ih => exact congrArg succ ih

theorem add_comm (a b : Natural) : add a b = add b a := by
  induction b with
  | zero => exact (zero_add a).symm
  | succ n ih =>
      change succ (add a n) = add (succ n) a
      rw [succ_add, ih]

theorem le_refl (a : Natural) : Le a a := by
  induction a with
  | zero => exact Le.zero _
  | succ n ih => exact Le.succ ih

theorem le_trans {a b c : Natural} (hab : Le a b) (hbc : Le b c) : Le a c := by
  induction hbc generalizing a with
  | zero n => cases hab; exact Le.zero _
  | succ h ih =>
      cases hab with
      | zero n => exact Le.zero _
      | succ h' => exact Le.succ (ih h')

theorem le_antisymm {a b : Natural} (hab : Le a b) (hba : Le b a) : a = b := by
  induction hab with
  | zero b => cases hba; rfl
  | succ h ih =>
      cases hba with
      | succ h' => exact congrArg succ (ih h')

theorem le_succ (a : Natural) : Le a (succ a) := by
  induction a with
  | zero => exact Le.zero _
  | succ n ih => exact Le.succ ih

theorem le_add_right (a b : Natural) : Le a (add a b) := by
  induction b with
  | zero => exact le_refl a
  | succ n ih => exact le_trans ih (le_succ _)

theorem add_le_add_right {a b : Natural} (h : Le a b) (c : Natural) :
    Le (add a c) (add b c) := by
  induction c with
  | zero => exact h
  | succ n ih => exact Le.succ ih

end Natural

/-- Syntax for arithmetic expressions with indexed variables. -/
inductive ArithExpr where
  | zero
  | var (index : Nat)
  | succ (arg : ArithExpr)
  | add (left right : ArithExpr)
  deriving Repr, DecidableEq

def ArithExpr.eval (env : Nat → Natural) : ArithExpr → Natural
  | .zero => .zero
  | .var n => env n
  | .succ a => .succ (a.eval env)
  | .add a b => Natural.add (a.eval env) (b.eval env)

/-- Arithmetic propositions interpreted using the library's numbers. -/
inductive ArithProp where
  | equal (left right : ArithExpr)
  | le (left right : ArithExpr)
  deriving Repr, DecidableEq

def ArithProp.denote (env : Nat → Natural) : ArithProp → Prop
  | .equal a b => a.eval env = b.eval env
  | .le a b => Natural.Le (a.eval env) (b.eval env)

theorem ArithProp.add_comm (env : Nat → Natural) (a b : ArithExpr) :
    (ArithProp.equal (.add a b) (.add b a)).denote env := Natural.add_comm _ _

theorem ArithProp.add_assoc (env : Nat → Natural) (a b c : ArithExpr) :
    (ArithProp.equal (.add (.add a b) c) (.add a (.add b c))).denote env :=
  Natural.add_assoc _ _ _

end MiniLean.Library
