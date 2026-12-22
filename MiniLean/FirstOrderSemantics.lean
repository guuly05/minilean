import MiniLean.FirstOrder

/-! Standard interpretations of first-order terms and formulas. -/
namespace MiniLean

structure FOModel (D : Type) where
  constant : Nat → D
  function : Nat → D → D
  predicate : Nat → D → Prop

def FOEnv.extend {D : Type} (value : D) (env : Nat → D) : Nat → D
  | 0 => value
  | n + 1 => env n

def FOEnv.insert {D : Type} (env : Nat → D) (index : Nat) (value : D) : Nat → D :=
  fun n => if n < index then env n else if n = index then value else env (n - 1)

theorem FOEnv.insert_zero {D : Type} (env : Nat → D) (value : D) :
    FOEnv.insert env 0 value = FOEnv.extend value env := by
  funext n
  cases n <;> simp [FOEnv.insert, FOEnv.extend]

def Term.denote {D : Type} (model : FOModel D) (env : Nat → D) : Term → D
  | .var n => env n
  | .constant n => model.constant n
  | .apply f arg => model.function f (arg.denote model env)

def FOFormula.denote {D : Type} (model : FOModel D) (env : Nat → D) : FOFormula → Prop
  | .predicate p arg => model.predicate p (arg.denote model env)
  | .falsum => False
  | .imp a b => a.denote model env → b.denote model env
  | .and a b => a.denote model env ∧ b.denote model env
  | .or a b => a.denote model env ∨ b.denote model env
  | .forall body => ∀ value, body.denote model (FOEnv.extend value env)
  | .exists body => ∃ value, body.denote model (FOEnv.extend value env)

theorem FOEnv.insert_extend {D : Type} (env : Nat → D) (index : Nat) (value fresh : D) :
    FOEnv.insert (FOEnv.extend fresh env) (index + 1) value =
      FOEnv.extend fresh (FOEnv.insert env index value) := by
  funext n
  cases n with
  | zero => simp [FOEnv.insert, FOEnv.extend]
  | succ n =>
      cases n with
      | zero => cases index <;> simp [FOEnv.insert, FOEnv.extend]
      | succ n =>
          by_cases h : n + 1 < index
          · simp [FOEnv.insert, FOEnv.extend, h, Nat.succ_lt_succ_iff]
          · by_cases e : n + 1 = index
            · simp [FOEnv.insert, FOEnv.extend, e, Nat.succ_lt_succ_iff]
            · simp [FOEnv.insert, FOEnv.extend, h, e, Nat.succ_lt_succ_iff]

theorem Term.shift_denote {D : Type} (model : FOModel D) (env : Nat → D)
    (value : D) (term : Term) :
    (Term.shift 1 term).denote model (FOEnv.extend value env) = term.denote model env := by
  induction term with
  | var n => simp [Term.shift, Term.shiftAbove, Term.denote, FOEnv.extend]
  | constant n => rfl
  | apply f arg ih =>
      change model.function f ((Term.shift 1 arg).denote model (FOEnv.extend value env)) = _
      rw [ih]
      rfl

theorem Term.instantiate_denote {D : Type} (model : FOModel D) (env : Nat → D)
    (index : Nat) (replacement term : Term) :
    (Term.instantiateAt index replacement term).denote model env =
      term.denote model (FOEnv.insert env index (replacement.denote model env)) := by
  induction term with
  | var n =>
      by_cases h : n < index
      · simp [Term.instantiateAt, Term.denote, FOEnv.insert, h]
      · by_cases e : n = index
        · subst n
          simp [Term.instantiateAt, Term.denote, FOEnv.insert]
        · simp [Term.instantiateAt, Term.denote, FOEnv.insert, h, e]
  | constant n => rfl
  | apply f arg ih =>
      change model.function f ((Term.instantiateAt index replacement arg).denote model env) = _
      rw [ih]
      rfl

theorem FOFormula.instantiate_denote {D : Type} (model : FOModel D)
    (env : Nat → D) (index : Nat) (replacement : Term) (formula : FOFormula) :
    (FOFormula.instantiateAt index replacement formula).denote model env =
      formula.denote model (FOEnv.insert env index (replacement.denote model env)) := by
  induction formula generalizing env index replacement with
  | predicate p term =>
      exact congrArg (model.predicate p) (Term.instantiate_denote model env index replacement term)
  | falsum => rfl
  | imp a b ia ib => simp [FOFormula.instantiateAt, FOFormula.denote, ia, ib]
  | and a b ia ib => simp [FOFormula.instantiateAt, FOFormula.denote, ia, ib]
  | or a b ia ib => simp [FOFormula.instantiateAt, FOFormula.denote, ia, ib]
  | «forall» body ih =>
      simp only [FOFormula.instantiateAt, FOFormula.denote]
      apply congrArg (fun p : D → Prop => ∀ v, p v)
      funext value
      rw [ih, Term.shift_denote, FOEnv.insert_extend]
  | «exists» body ih =>
      simp only [FOFormula.instantiateAt, FOFormula.denote]
      apply congrArg (fun p : D → Prop => ∃ v, p v)
      funext value
      rw [ih, Term.shift_denote, FOEnv.insert_extend]

theorem Term.rename_denote {D : Type} (model : FOModel D) (env : Nat → D)
    (rename : Nat → Nat) (term : Term) :
    (term.rename rename).denote model env = term.denote model (env ∘ rename) := by
  induction term with
  | var n => rfl
  | constant n => rfl
  | apply f arg ih =>
      change model.function f ((arg.rename rename).denote model env) = _
      rw [ih]
      rfl

theorem FOFormula.rename_denote {D : Type} (model : FOModel D) (env : Nat → D)
    (rename : Nat → Nat) (formula : FOFormula) :
    (formula.rename rename).denote model env = formula.denote model (env ∘ rename) := by
  induction formula generalizing env rename with
  | predicate p term => exact congrArg (model.predicate p) (Term.rename_denote model env rename term)
  | falsum => rfl
  | imp a b ia ib => simp [FOFormula.rename, FOFormula.denote, ia, ib]
  | and a b ia ib => simp [FOFormula.rename, FOFormula.denote, ia, ib]
  | or a b ia ib => simp [FOFormula.rename, FOFormula.denote, ia, ib]
  | «forall» body ih =>
      simp only [FOFormula.rename, FOFormula.denote]
      apply congrArg (fun p : D → Prop => ∀ v, p v)
      funext value
      rw [ih]
      have h : FOEnv.extend value env ∘ liftRename rename = FOEnv.extend value (env ∘ rename) := by
        funext n
        cases n <;> rfl
      rw [h]
  | «exists» body ih =>
      simp only [FOFormula.rename, FOFormula.denote]
      apply congrArg (fun p : D → Prop => ∃ v, p v)
      funext value
      rw [ih]
      have h : FOEnv.extend value env ∘ liftRename rename = FOEnv.extend value (env ∘ rename) := by
        funext n
        cases n <;> rfl
      rw [h]

theorem FOFormula.weaken_denote {D : Type} (model : FOModel D) (env : Nat → D)
    (value : D) (formula : FOFormula) :
    (formula.rename Nat.succ).denote model (FOEnv.extend value env) = formula.denote model env := by
  rw [FOFormula.rename_denote]
  rfl

end MiniLean
