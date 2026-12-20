import MiniLean.ProofTheory

/-!
# MiniLean.Checker

An executable type checker for MiniLean proof terms. `inferDetailed` reports
why a proof term is malformed; the `infer` and `check` wrappers retain the
small `Option` and `Bool` interface used by existing clients.
-/

namespace MiniLean

/-- A precise reason why a proof term failed to type check. -/
inductive CheckError where
  | missingAssumption (formula : Formula)
  | expectedImplication (actual : Formula)
  | argumentMismatch (expected actual : Formula)
  | expectedConjunction (actual : Formula)
  | expectedDisjunction (actual : Formula)
  | caseAssumptionMismatch (side : String) (expected actual : Formula)
  | caseResultMismatch (leftResult rightResult : Formula)
  | expectedFalse (actual : Formula)
  | goalMismatch (expected actual : Formula)
  deriving Repr, DecidableEq

/-- Check whether a formula appears in the context. -/
def Context.contains (ctx : Context) (p : Formula) : Bool :=
  decide (p ∈ ctx)

private theorem contains_mem {ctx : Context} {p : Formula}
    (h : Context.contains ctx p = true) : p ∈ ctx := by
  exact of_decide_eq_true h

private structure Certified (ctx : Context) (proof : Proof) where
  conclusion : Formula
  derivation : HasType ctx proof conclusion

/-! This is the executable checker implementation. Each successful branch
constructs a `HasType` derivation at the same time as its inferred formula. -/
private def inferCertified (ctx : Context) :
    (proof : Proof) → Except CheckError (Certified ctx proof)
  | .hypothesis p =>
      if h : Context.contains ctx p then
        .ok ⟨p, .hypothesis (contains_mem h)⟩
      else .error (.missingAssumption p)
  | .impIntro assumption body => do
      let bodyResult ← inferCertified (assumption :: ctx) body
      pure ⟨.imp assumption bodyResult.conclusion,
        .impIntro bodyResult.derivation⟩
  | .impElim function argument => do
      let functionResult ← inferCertified ctx function
      let argumentResult ← inferCertified ctx argument
      have functionDerivation : HasType ctx function functionResult.conclusion :=
        functionResult.derivation
      match fType : functionResult.conclusion with
      | .imp input output =>
          have functionDerivation' : HasType ctx function (.imp input output) := by
            rw [← fType]
            exact functionDerivation
          if hEq : input = argumentResult.conclusion then
            pure ⟨output, .impElim functionDerivation' (hEq ▸ argumentResult.derivation)⟩
          else .error (.argumentMismatch input argumentResult.conclusion)
      | actual => .error (.expectedImplication actual)
  | .andIntro left right => do
      let leftResult ← inferCertified ctx left
      let rightResult ← inferCertified ctx right
      pure ⟨.and leftResult.conclusion rightResult.conclusion,
        .andIntro leftResult.derivation rightResult.derivation⟩
  | .andLeft pair => do
      let pairResult ← inferCertified ctx pair
      match pType : pairResult.conclusion with
      | .and left right =>
          have pairDerivation : HasType ctx pair (.and left right) := by
            rw [← pType]
            exact pairResult.derivation
          pure ⟨left, .andLeft pairDerivation⟩
      | actual => .error (.expectedConjunction actual)
  | .andRight pair => do
      let pairResult ← inferCertified ctx pair
      match pType : pairResult.conclusion with
      | .and left right =>
          have pairDerivation : HasType ctx pair (.and left right) := by
            rw [← pType]
            exact pairResult.derivation
          pure ⟨right, .andRight pairDerivation⟩
      | actual => .error (.expectedConjunction actual)
  | .orLeft other proof => do
      let childResult ← inferCertified ctx proof
      pure ⟨.or childResult.conclusion other,
        .orLeft childResult.derivation⟩
  | .orRight other proof => do
      let childResult ← inferCertified ctx proof
      pure ⟨.or other childResult.conclusion,
        .orRight childResult.derivation⟩
  | .orElim disjunction leftAssumption leftCase rightAssumption rightCase => do
      let disjunctionResult ← inferCertified ctx disjunction
      match dType : disjunctionResult.conclusion with
      | .or left right =>
          have disjunctionDerivation : HasType ctx disjunction (.or left right) := by
            rw [← dType]
            exact disjunctionResult.derivation
          if hLeft : left = leftAssumption then
            if hRight : right = rightAssumption then
              let leftResult ← inferCertified (left :: ctx) leftCase
              let rightResult ← inferCertified (right :: ctx) rightCase
              if hResult : leftResult.conclusion = rightResult.conclusion then
                pure ⟨leftResult.conclusion,
                  .orElim disjunctionDerivation hLeft hRight
                    (hLeft ▸ leftResult.derivation)
                    (hRight ▸ (hResult ▸ rightResult.derivation))⟩
              else .error (.caseResultMismatch leftResult.conclusion rightResult.conclusion)
            else throw (.caseAssumptionMismatch "right" right rightAssumption)
          else throw (.caseAssumptionMismatch "left" left leftAssumption)
      | actual => .error (.expectedDisjunction actual)
  | .falseElim target proof => do
      let childResult ← inferCertified ctx proof
      match cType : childResult.conclusion with
      | .falsum =>
          have childDerivation : HasType ctx proof .falsum := by
            rw [← cType]
            exact childResult.derivation
          pure ⟨target, .falseElim childDerivation⟩
      | actual => .error (.expectedFalse actual)

/-- Infer a proof term's conclusion, reporting the rule that failed. -/
def inferDetailed (ctx : Context) (proof : Proof) : Except CheckError Formula := do
  match inferCertified ctx proof with
  | .ok certificate => .ok certificate.conclusion
  | .error err => .error err

/-- A successful inference result always carries a derivation in the
declarative natural-deduction specification. -/
theorem inferDetailed_hasType (ctx : Context) (proof : Proof) (goal : Formula)
    (h : inferDetailed ctx proof = .ok goal) : HasType ctx proof goal := by
  cases hc : inferCertified ctx proof with
  | error err => simp [inferDetailed, hc] at h
  | ok certificate =>
      simp only [inferDetailed, hc] at h
      injection h with hgoal
      subst goal
      exact certificate.derivation

/-- Check a proof against a goal while preserving detailed failure information. -/
def checkDetailed (goal : Formula) (proof : Proof) : Except CheckError Unit := do
  match inferDetailed [] proof with
  | .ok actual =>
      if actual == goal then .ok () else .error (.goalMismatch goal actual)
  | .error err => .error err

/-- Infer a proof term's conclusion, rejecting malformed terms with `none`. -/
def infer (ctx : Context) (proof : Proof) : Option Formula :=
  (inferDetailed ctx proof).toOption

/-- Accept a proof only when its inferred conclusion matches the requested goal. -/
def check (goal : Formula) (proof : Proof) : Bool :=
  match inferDetailed [] proof with
  | .ok actual => decide (actual = goal)
  | .error _ => false

/-- The Bool convenience checker agrees with the detailed goal checker. -/
theorem check_iff_checkDetailed (goal : Formula) (proof : Proof) :
    check goal proof = true ↔ checkDetailed goal proof = .ok () := by
  cases hinfer : inferDetailed [] proof with
  | error err => simp [check, checkDetailed, hinfer, Except.bind]
  | ok actual =>
      by_cases heq : actual = goal <;>
        simp [check, checkDetailed, hinfer, heq, Except.bind]

end MiniLean
