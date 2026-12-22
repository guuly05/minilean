-- Compose two pointwise implications under a universal quantifier.
fo theorem inclusion_transitivity : ∀ ((R0(x0) → R1(x0)) → (R1(x0) → R2(x0)) → (R0(x0) → R2(x0))) := allIntro(intro (R0(x0) → R1(x0)) => intro (R1(x0) → R2(x0)) => intro R0(x0) => apply(hyp(R1(x0) → R2(x0)), apply(hyp(R0(x0) → R1(x0)), hyp(R0(x0)))))
