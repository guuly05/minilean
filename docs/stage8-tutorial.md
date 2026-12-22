# Stage 8: From inclusions to finite sets

Run `lake build` from the repository root. This checks the library and the
proofs in `MiniLean/Library/Tutorial.lean` with Lean's kernel.

## Compose a chain of inclusions

`FiniteSet.Subset a b` means every member of `a` belongs to `b`.
`FiniteSet.subset_trans` composes two such inclusions. The relation module's
`Path` records any finite chain of steps, and `Path.fold` turns a path into a
single relation when the relation is reflexive and transitive.

```lean
import MiniLean.Library
open MiniLean.Library MiniLean.Library.FiniteSet

example {α : Type} {a b : FiniteSet α} (h : Path Subset a b) : Subset a b :=
  Path.fold subset_refl (fun hab hbc => subset_trans hab hbc) h
```

## Add a count argument

The list module proves that concatenation adds lengths. Finite set union
concatenates the stored lists, so `entryCount_union` gives the sum of the
entry counts. The natural number theorem `le_add_right` then proves that the
left count cannot decrease. `Tutorial.union_grows` combines that result with
`subset_union_left`:

```lean
import MiniLean.Library
open MiniLean.Library MiniLean.Library.FiniteSet

example {α : Type} (a b : FiniteSet α) :
    Subset a (union a b) ∧ Natural.Le a.entryCount (union a b).entryCount :=
  Tutorial.union_grows a b
```

The count measures entries, including duplicates; use `Equivalent` to reason
about membership independently of representation.

## Check an arithmetic derivation

`ArithProof` describes derivations over expressions. The tutorial's
`rearrange` proof first uses associativity, then lifts commutativity through
addition using `addCongr`. `rearrange_checked` verifies the result with
`checkArithmetic`; `checkArithmetic_sound` turns acceptance into a statement
about the library's natural numbers for any variable assignment. The checker
rejects mismatched intermediate expressions.

## Check a logical proof at the command line

The pointwise form of subset transitivity is a first-order logical theorem.
Inspect `examples/inclusion_transitivity.ml`, then run:

```sh
lake exe minilean examples/inclusion_transitivity.ml
```

The checker reports `inclusion_transitivity: accepted`. `allIntro` introduces
an arbitrary element, the three `intro` steps assume two inclusions and
membership, and the nested `apply` terms compose the implications. The
predicates `R0`, `R1`, and `R2` stand for membership in three sets. This
source exercise checks the logical argument; the library proof above also
uses the concrete finite set representation.
