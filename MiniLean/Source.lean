import MiniLean.Parser
import MiniLean.Checker
import MiniLean.FirstOrderParser
import MiniLean.FirstOrderSoundness
import MiniLean.Diagnostics

/-!
# MiniLean.Source

The line-oriented source file format and declaration checker.
-/

namespace MiniLean

structure SourceResult where
  name : String
  accepted : Bool
  position : Position
  diagnostic : Option String
  deriving Repr, DecidableEq

private def sourceError (line column : Nat) (message : String) : ParseError :=
  ⟨message, ⟨line, column⟩⟩

private def trim (value : String) : String :=
  let chars := value.toList.dropWhile Char.isWhitespace
  String.intercalate "" ((chars.reverse.dropWhile Char.isWhitespace).reverse.map String.singleton)

private def indentation (line : String) : Nat :=
  (line.toList.takeWhile Char.isWhitespace).length

private def adjustError (line column : Nat) (err : ParseError) : ParseError :=
  ⟨err.message, ⟨line + err.position.line - 1,
    if err.position.line == 1 then column + err.position.column - 1 else err.position.column⟩⟩

private def parseDeclaration (lineNo : Nat) (line : String) : Except ParseError (String × Formula × Proof) := do
  let trimmed := trim line
  let offset := indentation line
  if !trimmed.startsWith "theorem " then
    throw <| sourceError lineNo (offset + 1) "Expected a theorem declaration"
  let rest := trimmed.drop 8
  let nameParts := rest.splitOn " : "
  if nameParts.length < 2 then
    throw <| sourceError lineNo (offset + 9) "Expected ':' after theorem name"
  let name := nameParts[0]!
  if name.isEmpty || !(name.toList.head!.isAlpha || name.toList.head! == '_') ||
      name.toList.any (fun c => !(c.isAlphanum || c == '_')) then
    throw <| sourceError lineNo (offset + 9) "Invalid theorem name"
  let afterName := nameParts[1]!
  let pieces := afterName.splitOn " := "
  if pieces.length != 2 then
    throw <| sourceError lineNo (offset + 12 + name.length) "Expected ':=' before the proof term"
  let formulaText := pieces[0]!
  let proofText := pieces[1]!
  let formulaColumn := offset + 12 + name.length
  let proofColumn := formulaColumn + formulaText.length + 4
  let formula ← (parseFormula formulaText).mapError (adjustError lineNo formulaColumn)
  let proof ← (parseProof proofText).mapError (adjustError lineNo proofColumn)
  pure (name, formula, proof)

private def parseFirstOrderDeclaration (lineNo : Nat) (line : String) :
    Except ParseError (String × FOFormula × FOProof) := do
  let trimmed := trim line
  let offset := indentation line
  if !trimmed.startsWith "fo theorem " then
    throw <| sourceError lineNo (offset + 1) "Expected an 'fo theorem' declaration"
  let rest := trimmed.drop 11
  let nameParts := rest.splitOn " : "
  if nameParts.length < 2 then
    throw <| sourceError lineNo (offset + 12) "Expected ':' after theorem name"
  let name := nameParts[0]!
  if name.isEmpty || !(name.toList.head!.isAlpha || name.toList.head! == '_') ||
      name.toList.any (fun c => !(c.isAlphanum || c == '_')) then
    throw <| sourceError lineNo (offset + 12) "Invalid theorem name"
  let pieces := nameParts[1]!.splitOn " := "
  if pieces.length != 2 then
    throw <| sourceError lineNo (offset + 15 + name.length) "Expected ':=' before the proof term"
  let formulaText := pieces[0]!
  let proofText := pieces[1]!
  let formulaColumn := offset + 15 + name.length
  let proofColumn := formulaColumn + formulaText.length + 4
  let formula ← (parseFOFormula formulaText).mapError (adjustError lineNo formulaColumn)
  let proof ← (parseFOProof proofText).mapError (adjustError lineNo proofColumn)
  pure (name, formula, proof)

/-- Parse and check one theorem declaration per nonblank, noncomment line.
Lines beginning with `--` are ignored. -/
def checkSource (source : String) : Except ParseError (List SourceResult) := do
  let mut results := []
  let mut seen : List String := []
  for (line, index) in source.splitOn "\n" |>.zipIdx do
    let lineNo := index + 1
    let trimmed := trim line
    if trimmed.isEmpty || trimmed.startsWith "--" then continue
    let (name, diagnostic) ←
      if trimmed.startsWith "fo theorem " then do
        let (name, formula, proof) ← parseFirstOrderDeclaration lineNo line
        let diagnostic := match inferFO [] proof with
          | .error err => some err.describe
          | .ok actual => if actual == formula then none else some (FOCheckError.goalMismatch formula actual).describe
        pure (name, diagnostic)
      else do
        let (name, formula, proof) ← parseDeclaration lineNo line
        let diagnostic := match checkDetailed formula proof with
          | .ok () => none
          | .error err => some err.describe
        pure (name, diagnostic)
    if seen.contains name then
      throw <| sourceError lineNo (indentation line + (if trimmed.startsWith "fo theorem " then 12 else 9)) s!"Duplicate theorem '{name}'"
    seen := name :: seen
    let proofColumn := indentation line + (trimmed.splitOn " := ").head!.length + 5
    results := results ++ [⟨name, diagnostic.isNone, ⟨lineNo, proofColumn⟩, diagnostic⟩]
  pure results

def firstOrderSourceExample : Bool :=
  match checkSource "fo theorem quantified_identity : ∀ (R0(x0) → R0(x0)) := allIntro(intro R0(x0) => hyp(R0(x0)))" with
  | .ok [result] => result.accepted
  | _ => false

#guard firstOrderSourceExample

end MiniLean
