import MiniLean.FirstOrder

/-!
# MiniLean.FirstOrderChecker

Executable natural-deduction rules for first-order formulas. Quantifier rules
use de Bruijn instantiation and enforce eigenvariable freshness.
-/

namespace MiniLean

abbrev FOContext := List FOFormula

/-- Move assumptions under a new binder. -/
def FOContext.weaken (ctx : FOContext) : FOContext := ctx.map (·.rename Nat.succ)

/-- First-order proof terms, including universal and existential rules. -/
inductive FOProof where
  | hypothesis : FOFormula → FOProof
  | impIntro : FOFormula → FOProof → FOProof
  | impElim : FOProof → FOProof → FOProof
  | andIntro : FOProof → FOProof → FOProof
  | andLeft : FOProof → FOProof
  | andRight : FOProof → FOProof
  | orLeft : FOFormula → FOProof → FOProof
  | orRight : FOFormula → FOProof → FOProof
  | orElim : FOProof → FOFormula → FOProof → FOFormula → FOProof → FOProof
  | falseElim : FOFormula → FOProof → FOProof
  | forallIntro : FOProof → FOProof
  | forallElim : FOProof → Term → FOProof
  | existsIntro : Term → FOFormula → FOProof → FOProof
  | existsElim : FOProof → FOProof → FOProof
  deriving Repr, DecidableEq

/-- Structured errors reported by the first-order proof checker. -/
inductive FOCheckError where
  | missingAssumption (formula : FOFormula)
  | expectedImplication (actual : FOFormula)
  | argumentMismatch (expected actual : FOFormula)
  | expectedConjunction (actual : FOFormula)
  | expectedDisjunction (actual : FOFormula)
  | caseAssumptionMismatch (side : String) (expected actual : FOFormula)
  | caseResultMismatch (leftResult rightResult : FOFormula)
  | expectedFalse (actual : FOFormula)
  | goalMismatch (expected actual : FOFormula)
  | expectedUniversal (actual : FOFormula)
  | expectedExistential (actual : FOFormula)
  | witnessMismatch (expected actual : FOFormula)
  | eigenvariableInContext (formula : FOFormula)
  | eigenvariableInGoal (formula : FOFormula)
  deriving Repr, DecidableEq

def FOContext.contains (ctx : FOContext) (formula : FOFormula) : Bool :=
  ctx.any fun item => decide (item = formula)

def FOContext.eigenvariableFresh (ctx : FOContext) : Bool :=
  ctx.all fun formula => !formula.hasFreeVariableAt 0

/-- Infer the conclusion of a first-order proof or return its rule error. -/
def inferFO (ctx : FOContext) : FOProof → Except FOCheckError FOFormula
  | .hypothesis formula =>
      if ctx.contains formula then .ok formula else .error (.missingAssumption formula)
  | .impIntro assumption body => do
      let conclusion ← inferFO (assumption :: ctx) body
      pure (.imp assumption conclusion)
  | .impElim function argument => do
      let functionType ← inferFO ctx function
      let argumentType ← inferFO ctx argument
      match functionType with
      | .imp input output =>
          if input == argumentType then .ok output
          else .error (.argumentMismatch input argumentType)
      | actual => .error (.expectedImplication actual)
  | .andIntro left right => do
      let leftType ← inferFO ctx left
      let rightType ← inferFO ctx right
      pure (.and leftType rightType)
  | .andLeft pair => do
      match ← inferFO ctx pair with
      | .and left _ => pure left
      | actual => .error (.expectedConjunction actual)
  | .andRight pair => do
      match ← inferFO ctx pair with
      | .and _ right => pure right
      | actual => .error (.expectedConjunction actual)
  | .orLeft other proof => do
      let left ← inferFO ctx proof
      pure (.or left other)
  | .orRight other proof => do
      let right ← inferFO ctx proof
      pure (.or other right)
  | .orElim disjunction leftAssumption leftCase rightAssumption rightCase => do
      let disjunctionType ← inferFO ctx disjunction
      match disjunctionType with
      | .or left right => do
          if left != leftAssumption then
            throw (.caseAssumptionMismatch "left" left leftAssumption)
          if right != rightAssumption then
            throw (.caseAssumptionMismatch "right" right rightAssumption)
          let leftResult ← inferFO (leftAssumption :: ctx) leftCase
          let rightResult ← inferFO (rightAssumption :: ctx) rightCase
          if leftResult == rightResult then .ok leftResult
          else .error (.caseResultMismatch leftResult rightResult)
      | actual => .error (.expectedDisjunction actual)
  | .falseElim target proof => do
      match ← inferFO ctx proof with
      | .falsum => pure target
      | actual => .error (.expectedFalse actual)
  | .forallIntro body => do
      let bodyGoal ← inferFO (FOContext.weaken ctx) body
      pure (.forall bodyGoal)
  | .forallElim proof witness => do
      let quantified ← inferFO ctx proof
      match quantified with
      | .forall body => pure (body.instantiateAt 0 witness)
      | actual => .error (.expectedUniversal actual)
  | .existsIntro witness body proof => do
      let actual ← inferFO ctx proof
      let expected := body.instantiateAt 0 witness
      if actual == expected then pure (.exists body)
      else .error (.witnessMismatch expected actual)
  | .existsElim proof branch => do
      let quantified ← inferFO ctx proof
      match quantified with
      | .exists body =>
          let conclusion ← inferFO (body :: FOContext.weaken ctx) branch
          if conclusion.hasFreeVariableAt 0 then
            .error (.eigenvariableInGoal conclusion)
          else
            let outer := conclusion.instantiateAt 0 (.constant 0)
            if conclusion == outer.rename Nat.succ then pure outer
            else .error (.eigenvariableInGoal conclusion)
      | actual => .error (.expectedExistential actual)

/-- Check a closed first-order proof against a goal. -/
def checkFO (goal : FOFormula) (proof : FOProof) : Bool :=
  match inferFO [] proof with
  | .ok actual => decide (actual = goal)
  | .error _ => false

/-- Render first-order proof rules, including explicit witnesses. -/
def FOProof.pretty : FOProof → String
  | .hypothesis formula => s!"hyp({formula.pretty})"
  | .impIntro assumption body => s!"intro {assumption.pretty} => {body.pretty}"
  | .impElim fn arg => s!"apply({fn.pretty}, {arg.pretty})"
  | .andIntro left right => s!"pair({left.pretty}, {right.pretty})"
  | .andLeft pair => s!"left({pair.pretty})"
  | .andRight pair => s!"right({pair.pretty})"
  | .orLeft other proof => s!"inl[{other.pretty}]({proof.pretty})"
  | .orRight other proof => s!"inr[{other.pretty}]({proof.pretty})"
  | .orElim disj la left ra right =>
      s!"cases({disj.pretty}; {la.pretty} => {left.pretty}; {ra.pretty} => {right.pretty})"
  | .falseElim goal proof => s!"absurd[{goal.pretty}]({proof.pretty})"
  | .forallIntro body => s!"allIntro({body.pretty})"
  | .forallElim proof term => s!"allElim({proof.pretty}, {term.pretty})"
  | .existsIntro witness body proof =>
      s!"existsIntro[{witness.pretty}; {body.pretty}]({proof.pretty})"
  | .existsElim proof branch => s!"existsCases({proof.pretty}; {branch.pretty})"

def firstOrderIdentity : FOProof :=
  .forallIntro <| .impIntro (.predicate 0 (.var 0))
    (.hypothesis (.predicate 0 (.var 0)))

#guard checkFO
  (.forall (.imp (.predicate 0 (.var 0)) (.predicate 0 (.var 0))))
  firstOrderIdentity

def universalEliminationExample : Bool :=
  match inferFO [] (.forallElim firstOrderIdentity (.constant 2)) with
  | .ok formula => decide (formula =
      .imp (.predicate 0 (.constant 2)) (.predicate 0 (.constant 2)))
  | .error _ => false

def existentialIntroductionExample : Bool :=
  match inferFO [.predicate 1 (.constant 2)]
      (.existsIntro (.constant 2) (.predicate 1 (.var 0))
        (.hypothesis (.predicate 1 (.constant 2)))) with
  | .ok formula => decide (formula = .exists (.predicate 1 (.var 0)))
  | .error _ => false

#guard universalEliminationExample
#guard existentialIntroductionExample

def existentialEliminationExample : Bool := Id.run do
  let witnessFact := FOFormula.predicate 1 (.var 0)
  let conclusion := FOFormula.predicate 2 (.constant 0)
  let existential := FOFormula.exists (.and witnessFact conclusion)
  let proof := FOProof.existsElim (.hypothesis existential)
    (.andRight (.hypothesis (.and witnessFact conclusion)))
  match inferFO [existential] proof with
  | .ok formula => return decide (formula = conclusion)
  | .error _ => return false

def rejectsCapturedEigenvariable : Bool :=
  match inferFO [.predicate 0 (.var 0)]
      (.forallIntro (.hypothesis (.predicate 0 (.var 0)))) with
  | .error _ => true
  | _ => false

#guard existentialEliminationExample
#guard rejectsCapturedEigenvariable

-- Under a binder, an outer assumption at x0 moves to x1.
def weakenedAssumptionExample : Bool :=
  match inferFO [.predicate 0 (.var 0)]
      (.forallIntro (.hypothesis (.predicate 0 (.var 1)))) with
  | .ok formula => decide (formula = .forall (.predicate 0 (.var 1)))
  | .error _ => false

#guard weakenedAssumptionExample
#guard FOProof.pretty (.forallElim firstOrderIdentity (.constant 3)) ==
  "allElim(allIntro(intro R0(x0) => hyp(R0(x0))), c3)"

end MiniLean
