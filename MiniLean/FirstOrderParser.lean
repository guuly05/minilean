import MiniLean.FirstOrder
import MiniLean.Parser

/-!
# MiniLean.FirstOrderParser

Position-aware parser for the first-order syntax in `MiniLean.FirstOrder`.
The parser uses de Bruijn indices directly (`x0` is the nearest binder).
-/

namespace MiniLean

private abbrev FOParser := StateT (List Token) (Except ParseError)

private def foEndTokens (source : String) (tokens : List Token) : List Token :=
  let endPos := source.toList.foldl
    (fun pos c => if c == '\n' then ⟨pos.line + 1, 1⟩ else ⟨pos.line, pos.column + 1⟩)
    (⟨1, 1⟩ : Position)
  tokens ++ [⟨"<eof>", endPos⟩]

private def foFail (message : String) : FOParser α := do
  let tokens ← get
  let pos := (tokens.head?).map Token.position |>.getD ⟨1, 1⟩
  throw ⟨message, pos⟩

private def foTake (expected : String) : FOParser Unit := do
  let tokens ← get
  match tokens with
  | token :: rest =>
      if token.text == expected then set rest
      else if token.text == "<eof>" then
        throw ⟨s!"Expected '{expected}', found end of input", token.position⟩
      else throw ⟨s!"Expected '{expected}', found '{token.text}'", token.position⟩
  | [] => foFail s!"Expected '{expected}', found end of input"

private def suffixNat (lead token : String) : Option Nat :=
  if token.startsWith lead then (token.drop lead.length).toNat? else none

mutual
private partial def parseFOTermTokens : FOParser Term := do
  let tokens ← get
  match tokens with
  | token :: rest =>
      if token.text == "<eof>" then
        throw ⟨"Expected a term, found end of input", token.position⟩
      else if let some index := suffixNat "x" token.text then
        set rest
        pure (.var index)
      else if let some id := suffixNat "c" token.text then
        set rest
        pure (.constant id)
      else if let some id := suffixNat "f" token.text then
        set rest
        foTake "("
        let argument ← parseFOTermTokens
        foTake ")"
        pure (.apply id argument)
      else throw ⟨s!"Expected xN, cN, or fN(term), found '{token.text}'", token.position⟩
  | [] => foFail "Expected a term, found end of input"

private partial def parseFOAtom : FOParser FOFormula := do
  let tokens ← get
  match tokens with
  | token :: rest =>
      if token.text == "<eof>" then
        throw ⟨"Expected a first-order formula, found end of input", token.position⟩
      else if token.text == "⊥" || token.text == "false" then
        set rest
        pure .falsum
      else if token.text == "∀" || token.text == "∃" then
        set rest
        let body ← parseFOFormulaTokens
        if token.text == "∀" then pure (.forall body) else pure (.exists body)
      else if token.text == "(" then
        set rest
        let formula ← parseFOFormulaTokens
        foTake ")"
        pure formula
      else if let some id := suffixNat "R" token.text then
        set rest
        foTake "("
        let argument ← parseFOTermTokens
        foTake ")"
        pure (.predicate id argument)
      else throw ⟨s!"Expected a predicate, quantifier, falsehood, or '(', found '{token.text}'", token.position⟩
  | [] => foFail "Expected a first-order formula, found end of input"

private partial def parseFOConj : FOParser FOFormula := do
  let left ← parseFOAtom
  parseFOConjTail left

private partial def parseFOConjTail (left : FOFormula) : FOParser FOFormula := do
  let tokens ← get
  match tokens with
  | op :: rest =>
      if op.text == "∧" then
        set rest
        let right ← parseFOAtom
        parseFOConjTail (.and left right)
      else pure left
  | [] => pure left

private partial def parseFODisj : FOParser FOFormula := do
  let left ← parseFOConj
  parseFODisjTail left

private partial def parseFODisjTail (left : FOFormula) : FOParser FOFormula := do
  let tokens ← get
  match tokens with
  | op :: rest =>
      if op.text == "∨" then
        set rest
        let right ← parseFOConj
        parseFODisjTail (.or left right)
      else pure left
  | [] => pure left

private partial def parseFOFormulaTokens : FOParser FOFormula := do
  let left ← parseFODisj
  let tokens ← get
  match tokens with
  | op :: rest =>
      if op.text == "→" || op.text == "->" then
        set rest
        let right ← parseFOFormulaTokens
        pure (.imp left right)
      else pure left
  | [] => pure left
end

/-- Parse a first-order term and reject trailing input. -/
def parseFOTerm (source : String) : Except ParseError Term := do
  let tokens ← lex source
  let (term, rest) ← parseFOTermTokens.run (foEndTokens source tokens)
  match rest with
  | [token] =>
      if token.text == "<eof>" then pure term
      else .error ⟨"Unexpected trailing input", token.position⟩
  | token :: _ => .error ⟨"Unexpected trailing input", token.position⟩
  | [] => pure term

/-- Parse a first-order formula and reject trailing input. -/
def parseFOFormula (source : String) : Except ParseError FOFormula := do
  let tokens ← lex source
  let (formula, rest) ← parseFOFormulaTokens.run (foEndTokens source tokens)
  match rest with
  | [token] =>
      if token.text == "<eof>" then pure formula
      else .error ⟨"Unexpected trailing input", token.position⟩
  | token :: _ => .error ⟨"Unexpected trailing input", token.position⟩
  | [] => pure formula

def firstOrderParserExample : Bool :=
  match parseFOFormula "∀ R0(x0) → ∃ R1(f2(x0))" with
  | .ok formula => decide (formula = .forall (.imp (.predicate 0 (.var 0))
      (.exists (.predicate 1 (.apply 2 (.var 0))))))
  | .error _ => false

def firstOrderParserConnectiveExample : Bool :=
  match parseFOFormula "R0(c3) ∧ false" with
  | .ok formula => decide (formula = .and (.predicate 0 (.constant 3)) .falsum)
  | .error _ => false

def firstOrderTermParserExample : Bool :=
  match parseFOTerm "f2(c1)" with
  | .ok term => decide (term = .apply 2 (.constant 1))
  | .error _ => false

def firstOrderRoundTripExample : Bool :=
  let formula := .imp (.forall (.predicate 0 (.var 0)))
    (.and (.predicate 1 (.constant 2)) (.exists (.predicate 3 (.var 0))))
  match parseFOFormula formula.pretty with
  | .ok parsed => decide (parsed = formula)
  | .error _ => false

def firstOrderPositionErrorExample : Bool :=
  match parseFOFormula "R0(\n" with
  | .error err => decide (err.position.line = 2 && err.position.column = 1)
  | .ok _ => false

#guard firstOrderParserExample
#guard firstOrderParserConnectiveExample
#guard firstOrderTermParserExample
#guard firstOrderRoundTripExample
#guard firstOrderPositionErrorExample

end MiniLean
