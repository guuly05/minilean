# MiniLean

MiniLean is an educational proof assistant implemented in Lean 4. Its purpose
is to make the main pieces of a proof assistant understandable by building
them incrementally: a small logic, a proof language, a trusted checker, a
parser, proof-search tools, and a growing library of formalized mathematics.

The project itself is written in Lean. Lean's kernel checks the MiniLean
implementation, while MiniLean's own checker validates proof terms in the
MiniLean language. This separation makes the project useful both as a Lean
programming project and as a way to study how proof assistants are structured.

> **Project status:** MiniLean 0.1.0 includes propositional and first-order
> checking, soundness proofs, reusable libraries, and VS Code support.

## Goals

- Keep the trusted core small, explicit, and easy to audit.
- Make proof checking deterministic and executable.
- Explain every language feature with examples and documentation.
- Grow in independently understandable stages, with a working result at each
  stage.
- Use Lean's type system to state and prove properties about MiniLean itself.

## Current features

- Formula syntax for atomic propositions, falsehood, implication, conjunction,
  and disjunction.
- Proof-term syntax for assumptions, implication introduction and elimination,
  conjunction introduction and projections, disjunction introduction and
  elimination, and elimination from falsehood.
- A recursive checker that infers the conclusion of a proof term or rejects
  the term with `none`.
- A detailed checker API that reports why an inference or goal check failed,
  while retaining the original `Option` and `Bool` convenience functions.
- A `check` function that accepts a proof only when its inferred conclusion
  matches the requested theorem.
- Example proof terms for identity, modus ponens, and conjunction swapping.
- Precedence-aware formula rendering and compact proof-term rendering.
- Structured proof scripts with `intro`, `exact`, `apply`, `assumption`, and
  conjunction introduction and projection tactics.
- A Lean `Prop` interpretation for MiniLean formulas, including proved
  semantic expansions for negation and biconditional.

## Quick start

Install Lean 4 and Lake through [Elan](https://lean-lang.org/install/). The
toolchain is pinned in `lean-toolchain` so contributors use the same Lean
version.

From the repository root, build and run the executable:

```sh
lake build
lake exe minilean examples/identity.ml
lake exe minilean examples/quantified_identity.ml
```

Use `lake exe minilean --help` for CLI options. The [source grammar](docs/grammar.md)
describes declarations and proof terms. The [editor guide](editor/vscode/README.md)
explains how to run the VS Code extension and see goals and diagnostics.
See [architecture and trust](docs/architecture.md) for the scope of the
soundness results and [contributing](CONTRIBUTING.md) for the development workflow.

The examples in `MiniLean/Examples.lean` also contain `#eval` commands that
evaluate representative proof checks during compilation.

For diagnostics, use `inferDetailed` or `checkDetailed`. For example,
`inferDetailed [] (.hypothesis (.atom 1))` returns a `missingAssumption`
error. The simpler `infer` and `check` functions remain available when only
acceptance or rejection is needed.

Use `Formula.pretty` to render formulas with stable atom names (`P0`, `P1`,
and so on), `⊥`, `→`, `∧`, and `∨`. Conjunction binds more tightly than
disjunction, which binds more tightly than implication. Implication associates
to the right, and parentheses are added where needed to preserve the formula's
structure. `Proof.pretty` displays the proof constructors and their children
compactly for inspection. `MiniLean/Examples.lean` includes evaluated samples
of both renderers.

Negation and biconditional are abbreviations in the core: `p.neg` means
`p → false`, and `p.iff q` means `(p → q) ∧ (q → p)`. They introduce no
additional proof rules; proofs use the existing implication and conjunction
constructors. Contexts are lists. Adding an assumption prepends it, duplicates
are allowed, and lookup succeeds when the requested formula occurs anywhere in
the list. Repeated assumptions do not change proof acceptance.

## A first example

Formulas and proof terms are currently written directly as Lean values. This
proof constructs `P → P` by introducing `P` as an assumption and then using
that assumption:

```lean
open MiniLean

def p : Formula := .atom 0
def identity : Proof := .impIntro p (.hypothesis p)

#eval check (.imp p p) identity -- true
```

MiniLean uses these natural-deduction rules:

| Proof constructor | Meaning |
| --- | --- |
| `hypothesis p` | Use `p` when it is present in the context |
| `impIntro p body` | Assume `p` while proving `body`, yielding `p → body` |
| `impElim f x` | Apply a proof of an implication to a proof of its premise |
| `andIntro left right` | Build a conjunction from proofs of both sides |
| `andLeft pair`, `andRight pair` | Project either side of a conjunction |
| `orLeft q proof`, `orRight p proof` | Introduce one side of a disjunction |
| `orElim ...` | Prove a shared result by cases on a disjunction |
| `falseElim goal proof` | Derive any goal from falsehood |

## Project structure

```text
MiniLean/
  Core.lean       Formula, context, and proof-term syntax
  Checker.lean    Executable inference and theorem checking
  Pretty.lean     Formula and proof-term rendering
  Examples.lean   Sample proofs and evaluated checks
  Source.lean     Theorem declaration parsing and checking
  Tactic.lean    Structured tactic scripts and proof-term generation
  ProofTheory.lean Formula interpretation and declarative typing rules
  Soundness.lean Checker soundness theorems
  FirstOrder.lean First-order syntax and capture avoiding instantiation
  FirstOrderParser.lean Parser for first-order terms and formulas
  FirstOrderChecker.lean First-order proof rules and checker
  FirstOrderSemantics.lean First-order models and substitution lemmas
  FirstOrderSoundness.lean First-order checker soundness
  Library.lean    Public import for reusable developments
  Library/        Natural numbers, lists, relations, finite sets, and tutorial
MiniLean.lean       Public import for the checker and library
Main.lean         Command-line entry point
lakefile.toml     Lake package and targets
lean-toolchain    Pinned Lean version
```

## Roadmap

The stages below are deliberately ordered so each one leaves MiniLean in a
usable state. A stage is complete when its listed behavior is implemented,
documented, and covered by examples or properties.

### Stage 0 — Project foundation

**Purpose:** establish the Lean package and its first proof-checking loop.

**Work included:**

- Define formulas, contexts, and proof terms.
- Implement inference and goal checking.
- Include representative valid derivations.
- Document the package and pin its toolchain.

**Completion criteria:** `lake build` succeeds, the executable runs, and the
sample derivations are accepted.

**Status:** implemented.

### Stage 1 — Logic completeness and checker behavior

**Purpose:** make the core rules precise and the checker easy to exercise.

**Work included:**

- Add negation and biconditional abbreviations with explicitly documented
  expansions.
- Define a structured error type instead of returning only `none`, including
  errors for missing assumptions, wrong implication arguments, and invalid
  case branches.
- Add examples for every proof constructor, including rejected proof terms.
- Decide and document how duplicate assumptions and shadowing behave.
- Add context-management helpers and formula rendering suitable for errors.

**Completion criteria:** every core rule has positive and negative examples;
invalid proofs report which rule failed; the behavior of contexts is specified.

**Status:** implemented. `MiniLean/Examples.lean` covers every proof
constructor and representative checker errors. Contexts permit duplicate
assumptions, and lookup searches the whole list.

### Stage 2 — Formula and proof pretty-printing

**Purpose:** make MiniLean terms readable before introducing source files.

**Work included:**

- Print formulas with precedence-aware parentheses.
- Assign stable display names to atomic proposition IDs.
- Print proof trees in a compact, readable form.
- Add round-trip-oriented formatting conventions and examples.

**Completion criteria:** nested formulas render without ambiguity, and proof
trees can be inspected from the command line or in Lean examples.

**Status:** implemented. `Formula.pretty` uses stable atom names, precedence,
and parentheses to preserve nested formula structure. `Proof.pretty` renders
every proof constructor compactly, and examples exercise both functions.

### Stage 3 — Lexer and parser

**Purpose:** allow users to write MiniLean source instead of constructing Lean
datatypes by hand.

**Implemented:**

- Tokenize formulas and proof terms with one-based source positions.
- Parse formulas (`P0`, `false`, parentheses, `∧`, `∨`, and `→` or `->`)
  using the precedence `∧` then `∨` then `→`; conjunction and disjunction
  associate to the left, while implication associates to the right.
- Parse the proof forms emitted by `Proof.pretty`: `hyp`, `intro`, `apply`,
  `pair`, `left`, `right`, `inl`, `inr`, `cases`, and `absurd`.
- Report unexpected characters, malformed atoms, missing delimiters, unknown
  proof forms, and trailing input with line and column coordinates.
- Include successful parse examples and an invalid-character lexer example in
  `MiniLean/Examples.lean`.

**Completion criteria:** documented source snippets parse deterministically,
and syntax errors identify where parsing failed. The current parser handles
formulas and proof terms; declarations, contexts, and file-level syntax remain
part of Stage 4.

Formula and proof text can be parsed in Lean with `MiniLean.parseFormula` and
`MiniLean.parseProof`. For example, `P0 → (P1 ∧ P2)` parses as a formula, while
`intro P0 => hyp(P0)` parses as a proof term. The proof notation follows the
constructors shown by `Proof.pretty`, including `cases` for disjunction
elimination.

### Stage 4 — Source files and command-line checker

**Purpose:** make MiniLean useful as a standalone command-line tool.

**Implemented:**

- A line-oriented theorem declaration format with formula and proof terms.
- A command-line executable that reads and checks source files.
- Readable acceptance and rejection output, with line and column locations
  for syntax errors.
- Nonzero exit status for invalid command lines, source errors, and rejected
  theorems, plus `--help` usage output.

**Status:** implemented. Save declarations such as the following in a `.ml`
file and run `lake exe minilean examples.ml`:

```text
-- Each declaration occupies one line.
theorem identity : P0 → P0 := intro P0 => hyp(P0)
```

The grammar is `theorem NAME : FORMULA := PROOF`; blank lines and lines
beginning with `--` are ignored. Names use letters, digits, and underscores
and cannot begin with a digit. Each declaration is checked by the same core
checker used by Lean examples. Source formula and proof syntax is documented
in Stage 3 above.

### Stage 5 — Proof scripts and basic tactics

**Purpose:** reduce the amount of proof-term syntax users need to write.

**Implemented:**

- Define a structured tactic language whose branching forms contain one child
  script per subgoal.
- Implement `intro`, `exact`, `apply`, `assumption`, conjunction introduction,
  and conjunction projections.
- Display the current goal and local assumptions with `Tactic.goalPretty`.
- Translate successful scripts to proof terms and check the final result with
  the same core checker.
- Return structured errors for missing assumptions, mismatched goals, and
  invalid tactic applications.

**Status:** implemented. Scripts are built as values of `MiniLean.Tactic`;
for example, `Tactic.intro Tactic.assumption` proves `P0 → P0`. The
`MiniLean/Examples.lean` module includes scripts for identity, modus ponens,
and conjunction swapping. The tactic language produces ordinary `Proof`
terms, and `solve` checks each generated term against the requested goal.

### Stage 6 — Soundness connection

**Purpose:** establish a formal relationship between MiniLean proofs and Lean
propositions.

**Implemented:**

- Define `Formula.denote`, translating MiniLean atoms, falsehood, implication,
  conjunction, and disjunction into Lean `Prop` under an explicit valuation
  from atom IDs to propositions.
- Prove that the `neg` and `iff` abbreviations have their expected Lean
  interpretations.
- Define a declarative `HasType` judgment for MiniLean's natural-deduction
  proof rules and prove `HasType.sound`: every derivation gives a Lean proof
  under any valuation satisfying its local context.
- Construct a `HasType` derivation in every successful `inferDetailed` branch
  and prove `check_sound` for accepted closed proof terms.

**Remaining work:**

- Prove correctness of parsing from source text to the formula and proof
  syntax covered by this semantic theorem.

**Status:** implemented for proof terms. `MiniLean/ProofTheory.lean` defines
the interpretation, declarative typing relation, and `HasType.sound` theorem.
`MiniLean/Checker.lean` builds a typing derivation with each successful
inference and proves `inferDetailed_hasType`. `MiniLean/Soundness.lean` proves
the closed checker result:

```lean
check goal proof = true → goal.denote valuation
```

**Trusted computing base:** Lean's kernel checks the semantic and soundness
theorems. `check_sound` applies to the `Formula` and `Proof` values passed to
`check`; it does not prove that source text is parsed into the intended
values. Parser correctness and trust in the compiled executable/runtime are
outside this theorem.

### Stage 7 — Quantifiers and variables

**Purpose:** move from propositional logic to first-order logic.

**Implemented so far:**

- Add first-order terms, unary predicates, and universal and existential
  quantifiers in a separate syntax module.
- Represent bound variables with de Bruijn indices, where index zero names
  the nearest enclosing quantifier.
- Implement instantiation that removes the target variable, lowers outer
  indices, and lifts replacement terms while traversing quantifiers to prevent
  capture.
- Add compile-time examples for capture avoidance under one and multiple
  binders and inside function terms.
- Parse and pretty print terms, unary predicates, propositional connectives,
  and quantifiers, including position-aware first-order parse errors.
- Check parser behavior with compile-time parse examples and a
  formula-printing round trip.
- Add a separate first-order proof checker with the propositional rules,
  universal introduction/elimination, and existential introduction/elimination.
- Weaken outer assumptions under quantifier binders. Existential elimination
  requires the case result to be a weakening of an outer formula, preventing
  the temporary witness from escaping.
- Render first-order proof terms and include compile-time examples for
  quantified identity, specialization, witness introduction, case analysis,
  and rejected eigenvariable capture.
- Parse first-order proof terms, with a round-trip example for quantified
  identity.
- Accept first-order declarations using the `fo theorem` prefix. For example:

  ```text
  fo theorem quantified_identity : ∀ (R0(x0) → R0(x0)) := allIntro(intro R0(x0) => hyp(R0(x0)))
  ```

  `examples/quantified_identity.ml` demonstrates the format and can be checked
  with `lake exe minilean examples/quantified_identity.ml`.

**Status:** implemented. The syntax and substitution foundation are in
`MiniLean/FirstOrder.lean`; the parser, checker, and `fo theorem` source
integration are in `MiniLean/FirstOrderParser.lean`,
`MiniLean/FirstOrderChecker.lean`, and `MiniLean/Source.lean`.
`MiniLean/FirstOrderSemantics.lean` defines models and proves renaming and
capture-avoiding substitution preserve interpretation.
`MiniLean/FirstOrderSoundness.lean` proves `checkFO_sound`: an accepted proof
denotes a Lean proof in every model and environment. As with Stage 6, the theorem
applies to parsed syntax values; parser and executable correctness are outside it.

### Stage 8 — Arithmetic and reusable libraries

**Purpose:** provide useful developments users can build on.

**Implemented:**

- Define unary `Natural`, arithmetic expressions and propositions, and prove
  equality, addition, and order laws. An arithmetic proof checker validates
  explicit proof terms and has a semantic soundness theorem.
- Provide list length and append laws, relation paths, and finite sets with
  membership based equality and subset laws.
- Add a tutorial combining these modules, plus a source proof of pointwise
  inclusion transitivity checked by the MiniLean CLI.
- Include the library and tutorial in `lake build` through the `MiniLean` root.

**Status:** implemented. Import `MiniLean.Library` for the full library or
`MiniLean.Library.Natural`, `.Arithmetic`, `.Lists`, `.Relations`, or `.FiniteSets` for a
smaller dependency boundary. Names live in `MiniLean.Library`; operations and
laws specific to a type live in its namespace. `FiniteSet` stores a list and
compares sets by membership through `FiniteSet.Equivalent`; `entryCount`
counts stored entries, including duplicates.

See the [Stage 8 tutorial](docs/stage8-tutorial.md) for the multi-module proof
and the corresponding CLI exercise. Arithmetic proof terms are checked through
`checkArithmetic` in Lean; the CLI currently checks logical proof terms.

### Stage 9 — Usability, editor support, and release

**Purpose:** make the project comfortable to learn, contribute to, and use.

**Work to accomplish:**

- Improve diagnostics, source spans, and formatting consistency.
- Add editor integration where practical, such as syntax highlighting and
  goal display.
- Document architecture, grammar, trusted core, and contributor workflow.
- Add automated build and example-checking automation for GitHub.
- Publish a versioned release with a changelog and stable examples.

**Completion criteria:** a new user can install MiniLean, follow the tutorial,
check a proof file, and understand where to report issues or contribute.

**Status:** implemented. The CLI reports source locations and checker errors.
The VS Code extension provides highlighting, declared-goal hover, and diagnostics
on save. The project includes architecture and grammar guides, contribution
instructions, GitHub build and example checks, and a versioned release workflow.
See [the changelog](CHANGELOG.md) for release details.

## Future goals

The original roadmap through Stage 9 is complete. The next work can build on
the existing checker and editor support.

1. **Verify parsing.** State and prove that source parsing produces the
   intended syntax, including error locations and pretty-print round trips.
2. **Show interactive goals.** Extend the editor to display intermediate
   assumptions and goals while a proof is being constructed.
3. **Expose arithmetic in source files.** Add syntax and CLI checking for the
   sound arithmetic proof terms already available through the Lean library.
4. **Expand the library and automation.** Add more reusable mathematics and
   proof search with results checked by the core checker.
5. **Choose a license.** Select and add a license before inviting public reuse.

See [contributing](CONTRIBUTING.md) for the pull request checks and branch
protection policy.

## Design principles

1. **One checker:** parsed proofs, tactic-generated proofs, and hand-built
   examples all go through the same checker.
2. **Small trusted core:** convenience features may search for proofs, but they
   cannot declare a theorem accepted without core checking.
3. **Explicit semantics:** syntax and rules are documented before features are
   added.
4. **Useful errors:** rejected inputs should help users find the problem.
5. **Prove important properties:** where practical, formalize correctness
   claims about the checker and transformations.

## Contributing

Start with a roadmap stage or a focused issue. Keep changes small enough to
review, include examples for new language behavior, and update the relevant
documentation when syntax or semantics change. Before submitting a change, run
`lake build` and include the result in your pull request description.

## License

No license has been selected yet. Until one is added, the repository does not
grant permission to reuse or redistribute its contents beyond rights provided
by applicable law. Choose and add a license before inviting external reuse.
