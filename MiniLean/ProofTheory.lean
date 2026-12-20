import MiniLean.Core

namespace MiniLean

/-! Atomic proposition IDs are interpreted by an explicit valuation. -/
def Formula.denote (valuation : Nat → Prop) : Formula → Prop
  | .atom id => valuation id
  | .falsum => False
  | .imp p q => p.denote valuation → q.denote valuation
  | .and p q => p.denote valuation ∧ q.denote valuation
  | .or p q => p.denote valuation ∨ q.denote valuation

theorem Formula.denote_neg (valuation : Nat → Prop) (p : Formula) :
    p.neg.denote valuation ↔ ¬ p.denote valuation := by
  rfl

theorem Formula.denote_iff (valuation : Nat → Prop) (p q : Formula) :
    (p.iff q).denote valuation ↔
      (p.denote valuation → q.denote valuation) ∧
      (q.denote valuation → p.denote valuation) := by
  rfl

/-- A context is true when all its assumptions hold under a valuation. -/
def Context.denote (valuation : Nat → Prop) (ctx : Context) : Prop :=
  ∀ p, p ∈ ctx → p.denote valuation

/-- Declarative typing specification for MiniLean's natural-deduction rules.
The executable checker is intended to implement exactly this judgment. -/
inductive HasType : Context → Proof → Formula → Prop where
  | hypothesis {ctx p} : p ∈ ctx → HasType ctx (.hypothesis p) p
  | impIntro {ctx premise body conclusion} :
      HasType (premise :: ctx) body conclusion →
      HasType ctx (.impIntro premise body) (.imp premise conclusion)
  | impElim {ctx fn arg premise conclusion} :
      HasType ctx fn (.imp premise conclusion) →
      HasType ctx arg premise →
      HasType ctx (.impElim fn arg) conclusion
  | andIntro {ctx left rightProof leftGoal rightGoal} :
      HasType ctx left leftGoal →
      HasType ctx rightProof rightGoal →
      HasType ctx (.andIntro left rightProof) (.and leftGoal rightGoal)
  | andLeft {ctx pair left right} :
      HasType ctx pair (.and left right) →
      HasType ctx (.andLeft pair) left
  | andRight {ctx pair left right} :
      HasType ctx pair (.and left right) →
      HasType ctx (.andRight pair) right
  | orLeft {ctx proof left right} :
      HasType ctx proof left →
      HasType ctx (.orLeft right proof) (.or left right)
  | orRight {ctx proof left right} :
      HasType ctx proof right →
      HasType ctx (.orRight left proof) (.or left right)
  | orElim {ctx disj leftCase rightCase left right goal leftAssumption rightAssumption} :
      HasType ctx disj (.or left right) →
      left = leftAssumption →
      right = rightAssumption →
      HasType (leftAssumption :: ctx) leftCase goal →
      HasType (rightAssumption :: ctx) rightCase goal →
      HasType ctx (.orElim disj leftAssumption leftCase rightAssumption rightCase) goal
  | falseElim {ctx proof goal} :
      HasType ctx proof .falsum →
      HasType ctx (.falseElim goal proof) goal

/-- Every declaratively well-typed MiniLean proof denotes a Lean proof, for
any valuation that satisfies the local context. -/
theorem HasType.sound {valuation : Nat → Prop} {ctx : Context} {proof : Proof}
    {goal : Formula} (h : HasType ctx proof goal) :
    Context.denote valuation ctx → goal.denote valuation := by
  induction h with
  | hypothesis hp =>
      intro hctx
      exact hctx _ hp
  | impIntro body ih =>
      intro hctx hpremise
      apply ih
      intro formula hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact hpremise
      · exact hctx formula htail
  | impElim hfn harg ihfn iharg =>
      intro hctx
      exact ihfn hctx (iharg hctx)
  | andIntro hleft hright ihleft ihright =>
      intro hctx
      exact ⟨ihleft hctx, ihright hctx⟩
  | andLeft hp ih =>
      intro hctx
      exact (ih hctx).1
  | andRight hp ih =>
      intro hctx
      exact (ih hctx).2
  | orLeft hp ih =>
      intro hctx
      exact Or.inl (ih hctx)
  | orRight hp ih =>
      intro hctx
      exact Or.inr (ih hctx)
  | orElim hd heqLeft heqRight hl hr ihd ihl ihr =>
      intro hctx
      have hdisj := ihd hctx
      cases hdisj with
      | inl hleft =>
          apply ihl
          intro p hp
          rcases List.mem_cons.mp hp with heq | htail
          · cases heq
            exact heqLeft ▸ hleft
          · exact hctx p htail
      | inr hright =>
          apply ihr
          intro p hp
          rcases List.mem_cons.mp hp with heq | htail
          · cases heq
            exact heqRight ▸ hright
          · exact hctx p htail
  | falseElim hp ih =>
      intro hctx
      exact False.elim (ih hctx)

end MiniLean

