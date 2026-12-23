# Architecture and trust

MiniLean has two layers. Lean checks the implementation and its soundness
theorems. MiniLean checks the proof terms supplied to its own language.

The propositional syntax lives in `MiniLean/Core.lean`. `Checker.lean` infers
proof conclusions and builds derivations from `ProofTheory.lean`.
`Soundness.lean` connects successful checking to Lean propositions.

The first-order syntax and substitution operations live in
`MiniLean/FirstOrder.lean`. `FirstOrderChecker.lean` checks quantifier rules
and binder scopes. `FirstOrderSemantics.lean` defines models and proves
substitution laws. `FirstOrderSoundness.lean` proves `checkFO_sound`.

The parsers produce syntax values. `Source.lean` connects declarations to the
appropriate checker, and `Main.lean` handles files and exit codes. The
soundness results apply to syntax values accepted by the checkers. They do not
establish that source text was parsed as intended or that the compiled
executable and runtime behave correctly.

The reusable developments are available through `MiniLean.Library`. Its
arithmetic checker has its own soundness theorem in
`MiniLean/Library/Arithmetic.lean`. The VS Code extension invokes the CLI and
uses its diagnostics for saved files.
