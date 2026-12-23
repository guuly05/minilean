import MiniLean.Checker
import MiniLean.FirstOrderChecker
import MiniLean.Parser

/-! Human readable diagnostics for source files and checker failures. -/
namespace MiniLean

def CheckError.describe : CheckError → String
  | .missingAssumption p => s!"Missing assumption {p.pretty}"
  | .expectedImplication p => s!"Expected an implication, got {p.pretty}"
  | .argumentMismatch expected actual => s!"Expected argument {expected.pretty}, got {actual.pretty}"
  | .expectedConjunction p => s!"Expected a conjunction, got {p.pretty}"
  | .expectedDisjunction p => s!"Expected a disjunction, got {p.pretty}"
  | .caseAssumptionMismatch side expected actual => s!"{side} case expects {expected.pretty}, got {actual.pretty}"
  | .caseResultMismatch left right => s!"Case results differ: {left.pretty} and {right.pretty}"
  | .expectedFalse p => s!"Expected falsehood, got {p.pretty}"
  | .goalMismatch expected actual => s!"Expected {expected.pretty}, proved {actual.pretty}"

def FOCheckError.describe : FOCheckError → String
  | .missingAssumption p => s!"Missing assumption {p.pretty}"
  | .expectedImplication p => s!"Expected an implication, got {p.pretty}"
  | .argumentMismatch expected actual => s!"Expected argument {expected.pretty}, got {actual.pretty}"
  | .expectedConjunction p => s!"Expected a conjunction, got {p.pretty}"
  | .expectedDisjunction p => s!"Expected a disjunction, got {p.pretty}"
  | .caseAssumptionMismatch side expected actual => s!"{side} case expects {expected.pretty}, got {actual.pretty}"
  | .caseResultMismatch left right => s!"Case results differ: {left.pretty} and {right.pretty}"
  | .expectedFalse p => s!"Expected falsehood, got {p.pretty}"
  | .goalMismatch expected actual => s!"Expected {expected.pretty}, proved {actual.pretty}"
  | .expectedUniversal p => s!"Expected a universal formula, got {p.pretty}"
  | .expectedExistential p => s!"Expected an existential formula, got {p.pretty}"
  | .witnessMismatch expected actual => s!"Expected witness proof of {expected.pretty}, got {actual.pretty}"
  | .eigenvariableInContext p => s!"Variable occurs in assumption {p.pretty}"
  | .eigenvariableInGoal p => s!"Existential witness escapes in {p.pretty}"

/-- Format a location with its source line and a caret at the reported column. -/
def formatDiagnostic (path source : String) (position : Position) (message : String) : String :=
  let line := ((source.splitOn "\n")[position.line - 1]?).getD ""
  let padding := String.mk (line.toList.take (position.column - 1) |>.map fun _ => ' ')
  s!"{path}:{position.line}:{position.column}: error: {message}\n{line}\n{padding}^"

end MiniLean
