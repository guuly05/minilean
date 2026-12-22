import MiniLean.FirstOrderChecker
import MiniLean.FirstOrderSemantics

/-! Soundness of the executable first-order checker. -/
namespace MiniLean

def FOContext.denote {D : Type} (model : FOModel D) (env : Nat → D) (ctx : FOContext) : Prop :=
  ∀ formula, formula ∈ ctx → formula.denote model env

theorem FOContext.denote_cons {D : Type} {model : FOModel D} {env : Nat → D}
    {ctx : FOContext} {p : FOFormula} (hctx : ctx.denote model env)
    (hp : p.denote model env) : FOContext.denote model env (p :: ctx) := by
  intro q hq
  rcases List.mem_cons.mp hq with h | h
  · subst q; exact hp
  · exact hctx q h

theorem FOContext.denote_weaken {D : Type} {model : FOModel D} {env : Nat → D}
    {ctx : FOContext} (hctx : ctx.denote model env) (value : D) :
    (ctx.weaken).denote model (FOEnv.extend value env) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, hp, heq⟩
  subst q
  rw [FOFormula.weaken_denote]
  exact hctx p hp

set_option maxHeartbeats 2000000 in
theorem inferFO_sound {D : Type} (model : FOModel D) (proof : FOProof)
    (ctx : FOContext) (goal : FOFormula) (env : Nat → D)
    (h : inferFO ctx proof = .ok goal) :
    ctx.denote model env → goal.denote model env := by
  induction proof generalizing ctx goal env with
  | hypothesis p =>
      simp only [inferFO] at h
      split at h
      · rename_i hc
        cases h
        intro hctx
        apply hctx
        simpa [FOContext.contains, List.any_eq_true] using hc
      · contradiction
  | impIntro p body ih =>
      cases hb : inferFO (p :: ctx) body with
      | error err => simp [inferFO, hb, Bind.bind, Functor.map, Except.bind, Except.map, pure] at h
      | ok b =>
          have he : FOFormula.imp p b = goal := by
            have hh : (Except.ok (FOFormula.imp p b) : Except FOCheckError FOFormula) = .ok goal := by
              simpa [inferFO, hb, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] using h
            exact Except.ok.inj hh
          subst goal
          intro hctx hp
          exact ih (p :: ctx) b env hb (FOContext.denote_cons hctx hp)
  | andIntro left right il ir =>
      cases hl : inferFO ctx left with
      | error err => simp [inferFO, hl, Bind.bind, Functor.map, Except.bind, Except.map, pure] at h
      | ok l =>
        cases hr : inferFO ctx right with
        | error err => simp [inferFO, hl, hr, Bind.bind, Functor.map, Except.bind, Except.map, pure] at h
        | ok r =>
          simp [inferFO, hl, hr, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
          subst goal
          intro hctx
          exact ⟨il ctx l env hl hctx, ir ctx r env hr hctx⟩
  | impElim fn arg ifn iarg =>
      cases hf : inferFO ctx fn with
      | error err => simp [inferFO, hf, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
      | ok f =>
        cases ha : inferFO ctx arg with
        | error err => simp [inferFO, hf, ha, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
        | ok a =>
          cases f <;> simp [inferFO, hf, ha, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
          rename_i p q
          by_cases he : p = a
          · subst a
            simp at h
            subst goal
            intro hctx
            exact (ifn ctx (.imp p q) env hf hctx) (iarg ctx p env ha hctx)
          · simp [he] at h
  | andLeft pair ih =>
      cases hp : inferFO ctx pair with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        cases p <;> simp [inferFO, hp, Bind.bind, Except.bind, pure, Except.pure] at h
        rename_i a b
        subst goal
        intro hctx
        exact (ih ctx (.and a b) env hp hctx).1
  | andRight pair ih =>
      cases hp : inferFO ctx pair with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        cases p <;> simp [inferFO, hp, Bind.bind, Except.bind, pure, Except.pure] at h
        rename_i a b
        subst goal
        intro hctx
        exact (ih ctx (.and a b) env hp hctx).2
  | orLeft other proof ih =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
      | ok p =>
        simp [inferFO, hp, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
        subst goal
        intro hctx
        exact Or.inl (ih ctx p env hp hctx)
  | orRight other proof ih =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
      | ok p =>
        simp [inferFO, hp, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
        subst goal
        intro hctx
        exact Or.inr (ih ctx p env hp hctx)
  | falseElim target proof ih =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        cases p <;> simp [inferFO, hp, Bind.bind, Except.bind, pure, Except.pure] at h
        subst goal
        intro hctx
        exact (ih ctx .falsum env hp hctx).elim
  | forallElim proof witness ih =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        cases p <;> simp [inferFO, hp, Bind.bind, Except.bind, pure, Except.pure] at h
        rename_i body
        subst goal
        intro hctx
        have hb := ih ctx (.forall body) env hp hctx (witness.denote model env)
        rw [FOFormula.instantiate_denote, FOEnv.insert_zero]
        exact hb
  | existsIntro witness body proof ih =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        by_cases he : p = FOFormula.instantiateAt 0 witness body
        · subst p
          simp [inferFO, hp, Bind.bind, Except.bind, pure, Except.pure] at h
          subst goal
          intro hctx
          refine ⟨witness.denote model env, ?_⟩
          have hb := ih ctx _ env hp hctx
          rw [FOFormula.instantiate_denote, FOEnv.insert_zero] at hb
          exact hb
        · simp [inferFO, hp, he, Bind.bind, Except.bind] at h
  | orElim disj la left ra right id il ir =>
      cases hd : inferFO ctx disj with
      | error err => simp [inferFO, hd, Bind.bind, Except.bind] at h
      | ok d =>
        cases d <;> simp [inferFO, hd, Bind.bind, Except.bind] at h
        rename_i a b
        by_cases ha : a = la
        · subst la
          by_cases hb : b = ra
          · subst ra
            cases hl : inferFO (a :: ctx) left with
            | error err => simp [hl, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
            | ok l =>
              cases hr : inferFO (b :: ctx) right with
              | error err => simp [hl, hr, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
              | ok r =>
                by_cases he : l = r
                · subst r
                  simp [hl, hr, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
                  subst goal
                  intro hctx
                  rcases id ctx (.or a b) env hd hctx with hleft | hright
                  · exact il (a :: ctx) l env hl (FOContext.denote_cons hctx hleft)
                  · exact ir (b :: ctx) l env hr (FOContext.denote_cons hctx hright)
                · simp [hl, hr, he, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
          · simp [hb, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
        · simp [ha, Bind.bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at h
  | forallIntro body ih =>
      cases hb : inferFO (FOContext.weaken ctx) body with
      | error err => simp [inferFO, hb, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
      | ok b =>
        simp [inferFO, hb, Bind.bind, Functor.map, Except.bind, Except.map, pure, Except.pure] at h
        subst goal
        intro hctx value
        exact ih _ b _ hb (FOContext.denote_weaken hctx value)
  | existsElim proof branch ip ib =>
      cases hp : inferFO ctx proof with
      | error err => simp [inferFO, hp, Bind.bind, Except.bind] at h
      | ok p =>
        cases p <;> simp [inferFO, hp, Bind.bind, Except.bind] at h
        rename_i body
        cases hb : inferFO (body :: FOContext.weaken ctx) branch with
        | error err => simp [hb, Bind.bind, Except.bind] at h
        | ok b =>
          by_cases hf : b.hasFreeVariableAt 0 = true
          · simp [hb, hf, Bind.bind, Except.bind] at h
          · let outer := b.instantiateAt 0 (.constant 0)
            by_cases he : b = outer.rename Nat.succ
            · simp [hb, hf, Bind.bind, Except.bind, pure, Except.pure] at h
              change (if b = outer.rename Nat.succ then Except.ok outer else Except.error _) = _ at h
              rw [if_pos he] at h
              injection h with h
              subst goal
              intro hctx
              rcases ip ctx (.exists body) env hp hctx with ⟨value, hv⟩
              have hbody := ib _ b (FOEnv.extend value env) hb
                (FOContext.denote_cons (FOContext.denote_weaken hctx value) hv)
              rw [he, FOFormula.weaken_denote] at hbody
              exact hbody
            · simp [hb, hf, Bind.bind, Except.bind, pure, Except.pure] at h
              change (if b = outer.rename Nat.succ then Except.ok outer else Except.error _) = _ at h
              rw [if_neg he] at h
              cases h

/-- An accepted closed first-order proof is valid in every interpretation. -/
theorem checkFO_sound {D : Type} (model : FOModel D) (env : Nat → D)
    (goal : FOFormula) (proof : FOProof) (accepted : checkFO goal proof = true) :
    goal.denote model env := by
  unfold checkFO at accepted
  cases h : inferFO [] proof with
  | error err => simp [h] at accepted
  | ok actual =>
      simp [h] at accepted
      subst goal
      exact inferFO_sound model proof [] actual env h (by intro p hp; cases hp)

end MiniLean
