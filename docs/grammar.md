# Source grammar

Each declaration occupies one line. Blank lines and lines beginning with `--`
are ignored. Names begin with a letter or underscore and continue with letters,
digits, or underscores. Names must be unique within a file.

```text
theorem identity : P0 → P0 := intro P0 => hyp(P0)
fo theorem quantified_identity : ∀ (R0(x0) → R0(x0)) := allIntro(intro R0(x0) => hyp(R0(x0)))
```

Propositional formulas use `P0`, `P1`, `false` or `⊥`, parentheses, `∧`, `∨`,
and `→` or `->`. Conjunction binds most tightly, followed by disjunction and
implication. Implication associates to the right.

First-order formulas use `R0(term)` for unary predicates and also support
`∀` and `∃`. Terms are `xN`, `cN`, or `fN(term)`. Variable indices use de
Bruijn notation, with `x0` naming the nearest binder. Quantifiers extend over
the formula to their right, so use parentheses to delimit their bodies.

Proof terms use `hyp(F)`, `intro F => proof`, `apply(p, q)`, `pair(p, q)`,
`left(p)`, `right(p)`, `inl[F](p)`, `inr[F](p)`, `absurd[F](p)`, and
`cases(p; F => q; G => r)`. First-order proofs additionally use `allIntro(p)`,
`allElim(p, term)`, `existsIntro[term; F](p)`, and `existsCases(p; q)`.
Under a binder, outer assumptions move up one variable index.

Run `lake exe minilean <file>` to check declarations. Exit status zero means
all declarations were accepted, one indicates a file or proof error, and two
indicates invalid command usage. Syntax errors include a source location and
caret. Proof errors point to the start of the proof and describe the failed
rule.
