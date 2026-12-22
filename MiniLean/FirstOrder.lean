/-!
# MiniLean.FirstOrder

First-order syntax with de Bruijn indexed variables. Instantiating a variable
removes its index from the surrounding scope, and lifts the replacement when
crossing a binder to prevent variable capture.
-/

namespace MiniLean

/-- First-order terms. Variables use de Bruijn indices; index zero is the
nearest enclosing quantifier. -/
inductive Term where
  | var : Nat → Term
  | constant : Nat → Term
  | apply : Nat → Term → Term
  deriving DecidableEq, Repr

/-! Shift variables at or above `cutoff`, used to lift a term under binders. -/
def Term.shiftAbove (cutoff amount : Nat) : Term → Term
  | .var index => if index < cutoff then .var index else .var (index + amount)
  | .constant id => .constant id
  | .apply function arg => .apply function (Term.shiftAbove cutoff amount arg)

/-- Shift every free variable index by `amount`. -/
def Term.shift (amount : Nat) (term : Term) : Term :=
  Term.shiftAbove 0 amount term

/-! Instantiate and remove the variable at `index`. Indices above it are
decremented because one binder has left scope. -/
def Term.instantiateAt (index : Nat) (replacement : Term) : Term → Term
  | .var current =>
      if current < index then .var current
      else if current == index then replacement
      else .var (current - 1)
  | .constant id => .constant id
  | .apply function arg =>
      .apply function (Term.instantiateAt index replacement arg)

/-- First-order formulas extend the propositional connectives with predicates
and universal and existential quantifiers. -/
inductive FOFormula where
  | predicate : Nat → Term → FOFormula
  | falsum : FOFormula
  | imp : FOFormula → FOFormula → FOFormula
  | and : FOFormula → FOFormula → FOFormula
  | or : FOFormula → FOFormula → FOFormula
  | forall : FOFormula → FOFormula
  | exists : FOFormula → FOFormula
  deriving DecidableEq, Repr

/-! Instantiate a variable in every term occurrence. Under either quantifier,
the target and replacement are lifted one level to avoid capture. -/
def FOFormula.instantiateAt (index : Nat) (replacement : Term) : FOFormula → FOFormula
  | .predicate id args =>
      .predicate id (Term.instantiateAt index replacement args)
  | .falsum => .falsum
  | .imp left right =>
      .imp (left.instantiateAt index replacement) (right.instantiateAt index replacement)
  | .and left right =>
      .and (left.instantiateAt index replacement) (right.instantiateAt index replacement)
  | .or left right =>
      .or (left.instantiateAt index replacement) (right.instantiateAt index replacement)
  | .forall body =>
      .forall (body.instantiateAt (index + 1) (replacement.shift 1))
  | .exists body =>
      .exists (body.instantiateAt (index + 1) (replacement.shift 1))

/-- Lift a variable renaming through one binder. -/
def liftRename (rename : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rename n + 1

def Term.rename (rename : Nat → Nat) : Term → Term
  | .var n => .var (rename n)
  | .constant n => .constant n
  | .apply f arg => .apply f (arg.rename rename)

/-- Rename free variables, preserving variables bound by quantifiers. -/
def FOFormula.rename (rename : Nat → Nat) : FOFormula → FOFormula
  | .predicate p arg => .predicate p (arg.rename rename)
  | .falsum => .falsum
  | .imp a b => .imp (a.rename rename) (b.rename rename)
  | .and a b => .and (a.rename rename) (b.rename rename)
  | .or a b => .or (a.rename rename) (b.rename rename)
  | .forall body => .forall (body.rename (liftRename rename))
  | .exists body => .exists (body.rename (liftRename rename))

/-- Whether a term contains the variable at the given de Bruijn index. -/
def Term.hasVariableAt (index : Nat) : Term → Bool
  | .var current => decide (current == index)
  | .constant _ => false
  | .apply _ arg => arg.hasVariableAt index

/-- Whether a formula contains a free variable at the given index. -/
def FOFormula.hasFreeVariableAt (index : Nat) : FOFormula → Bool
  | .predicate _ term => term.hasVariableAt index
  | .falsum => false
  | .imp left right | .and left right | .or left right =>
      left.hasFreeVariableAt index || right.hasFreeVariableAt index
  | .forall body | .exists body => body.hasFreeVariableAt (index + 1)

def Term.pretty : Term → String
  | .var index => s!"x{index}"
  | .constant id => s!"c{id}"
  | .apply function arg => s!"f{function}({arg.pretty})"

private def FOFormula.renderPrec : FOFormula → Nat → String
  | .predicate id arg, _ => s!"R{id}({arg.pretty})"
  | .falsum, _ => "⊥"
  | .imp left right, prec =>
      let text := s!"{left.renderPrec 2} → {right.renderPrec 1}"
      if prec > 1 then s!"({text})" else text
  | .or left right, prec =>
      let text := s!"{left.renderPrec 2} ∨ {right.renderPrec 3}"
      if prec > 2 then s!"({text})" else text
  | .and left right, prec =>
      let text := s!"{left.renderPrec 3} ∧ {right.renderPrec 4}"
      if prec > 3 then s!"({text})" else text
  | .forall body, prec =>
      let text := s!"∀ {body.renderPrec 0}"
      if prec > 0 then s!"({text})" else text
  | .exists body, prec =>
      let text := s!"∃ {body.renderPrec 0}"
      if prec > 0 then s!"({text})" else text

/-- Render first-order formulas using indexed variables and predicate names. -/
def FOFormula.pretty (formula : FOFormula) : String := formula.renderPrec 0

/-- Replacing the free variable `x0` under a quantifier lifts it to `x1`, so
the quantified variable remains `x0` and cannot capture the replacement. -/
def captureAvoidanceExample : FOFormula :=
  .forall (.predicate 0 (.var 1))

def captureAvoidanceResult : FOFormula :=
  captureAvoidanceExample.instantiateAt 0 (.var 0)

#guard captureAvoidanceResult == .forall (.predicate 0 (.var 1))

/-! Instantiation also works beneath multiple binders and inside function
arguments; variables beyond the removed index move down by one. -/
def nestedCaptureAvoidanceExample : FOFormula :=
  .forall (.exists (.predicate 0 (.apply 1 (.var 2))))

def nestedCaptureAvoidanceResult : FOFormula :=
  nestedCaptureAvoidanceExample.instantiateAt 0 (.var 0)

#guard nestedCaptureAvoidanceResult ==
  .forall (.exists (.predicate 0 (.apply 1 (.var 2))))

#guard Term.instantiateAt 0 (.constant 7) (.apply 1 (.var 2)) ==
  .apply 1 (.var 1)

end MiniLean
