import MiniLean.Library.Natural

/-! Executable arithmetic proof terms over the library's expressions. -/
namespace MiniLean.Library

inductive ArithProof where
  | refl (a : ArithExpr)
  | symm (proof : ArithProof)
  | trans (left right : ArithProof)
  | addCongr (left right : ArithProof)
  | addZero (a : ArithExpr)
  | zeroAdd (a : ArithExpr)
  | addAssoc (a b c : ArithExpr)
  | addComm (a b : ArithExpr)
  | leRefl (a : ArithExpr)
  | leTrans (left right : ArithProof)
  deriving Repr, DecidableEq

/-- Infer the proposition proved by a term, rejecting mismatched premises. -/
def ArithProof.infer : ArithProof → Option ArithProp
  | .refl a => some (.equal a a)
  | .addZero a => some (.equal (.add a .zero) a)
  | .zeroAdd a => some (.equal (.add .zero a) a)
  | .addAssoc a b c => some (.equal (.add (.add a b) c) (.add a (.add b c)))
  | .addComm a b => some (.equal (.add a b) (.add b a))
  | .leRefl a => some (.le a a)
  | .symm p => do
      match ← p.infer with
      | .equal a b => some (.equal b a)
      | _ => none
  | .trans p q => do
      match ← p.infer, ← q.infer with
      | .equal a b, .equal b' c => if b == b' then some (.equal a c) else none
      | _, _ => none
  | .addCongr p q => do
      match ← p.infer, ← q.infer with
      | .equal a b, .equal c d => some (.equal (.add a c) (.add b d))
      | _, _ => none
  | .leTrans p q => do
      match ← p.infer, ← q.infer with
      | .le a b, .le b' c => if b == b' then some (.le a c) else none
      | _, _ => none

def checkArithmetic (goal : ArithProp) (proof : ArithProof) : Bool :=
  proof.infer == some goal

set_option maxHeartbeats 1000000 in
theorem ArithProof.infer_sound (env : Nat → Natural) (proof : ArithProof) (goal : ArithProp)
    (h : proof.infer = some goal) : goal.denote env := by
  induction proof generalizing goal with
  | refl a => cases h; rfl
  | addZero a => cases h; rfl
  | zeroAdd a => cases h; exact Natural.zero_add _
  | addAssoc a b c => cases h; exact Natural.add_assoc _ _ _
  | addComm a b => cases h; exact Natural.add_comm _ _
  | leRefl a => cases h; exact Natural.le_refl _
  | symm p ih =>
      cases hp : p.infer with
      | none => simp [ArithProof.infer, hp] at h
      | some a =>
        cases a <;> simp [ArithProof.infer, hp] at h
        subst goal
        exact (ih _ hp).symm
  | trans p q ip iq =>
      cases hp : p.infer with
      | none => simp [ArithProof.infer, hp] at h
      | some a =>
        cases hq : q.infer with
        | none => simp [ArithProof.infer, hp, hq] at h
        | some b =>
          cases a <;> cases b <;> simp [ArithProof.infer, hp, hq] at h
          rename_i a b b' c
          rcases h with ⟨he, h⟩
          subst b'
          cases h
          exact (ip _ hp).trans (iq _ hq)
  | addCongr p q ip iq =>
      cases hp : p.infer with
      | none => simp [ArithProof.infer, hp] at h
      | some a =>
        cases hq : q.infer with
        | none => simp [ArithProof.infer, hp, hq] at h
        | some b =>
          cases a <;> cases b <;> simp [ArithProof.infer, hp, hq] at h
          subst goal
          exact (congrArg (fun x => Natural.add x _) (ip _ hp)).trans
            (congrArg (Natural.add _) (iq _ hq))
  | leTrans p q ip iq =>
      cases hp : p.infer with
      | none => simp [ArithProof.infer, hp] at h
      | some a =>
        cases hq : q.infer with
        | none => simp [ArithProof.infer, hp, hq] at h
        | some b =>
          cases a <;> cases b <;> simp [ArithProof.infer, hp, hq] at h
          rename_i a b b' c
          rcases h with ⟨he, h⟩
          subst b'
          cases h
          exact Natural.le_trans (ip _ hp) (iq _ hq)

theorem checkArithmetic_sound (env : Nat → Natural) (goal : ArithProp) (proof : ArithProof)
    (accepted : checkArithmetic goal proof = true) : goal.denote env := by
  exact proof.infer_sound env goal (beq_iff_eq.mp accepted)

end MiniLean.Library
