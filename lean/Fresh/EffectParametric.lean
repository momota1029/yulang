import Fresh.EffectShallowRuntime

/-! Eliminate one universal variable while keeping all other choices
    fixed. Two different atomic heads suffice for the finite nominal
    tree order. This argument depends on its exact structural rules. -/
namespace Fresh.Effect.Parametric
open Interval
open Named (Term Value eval)
open Center (Le)

inductive Family (x : Value) : Value → Value → Value → Prop where
  | hole : Family x (.atom .int) (.atom .str) x
  | any : Family x .any .any .any
  | atom (b) : Family x (.atom b) (.atom b) (.atom b)
  | app {a b c} (key) : Family x a b c → Family x (.app key a) (.app key b) (.app key c)
  | arr {a b c p q r} : Family x a b c → Family x p q r →
      Family x (.arr a p) (.arr b q) (.arr c r)

def vary (ρ : Substitution) (i : Nat) (x : Value) : Substitution :=
  fun j => if j = i then x else ρ j

variable {x a b c p q r : Value}

theorem constant (x t : Value) : Family x t t t := by
  induction t with
  | var i => exact nomatch i
  | any => exact .any
  | atom b => exact .atom b
  | app k _ ih => exact .app k ih
  | arr _ _ l h => exact .arr l h

theorem evaluated (ρ i x) (t : Term) : Family x
    (eval (vary ρ i (.atom .int)) t) (eval (vary ρ i (.atom .str)) t)
    (eval (vary ρ i x) t) := by
  induction t with
  | var j =>
    by_cases e : j = i
    · simp only [eval,vary,e,ite_true]; exact .hole
    · simp only [eval,vary,ite_eq_right e]; exact constant x _
  | any => exact .any
  | atom b => exact .atom b
  | app k _ ih => exact .app k ih
  | arr _ _ l h => exact .arr l h

def Both (d : Center.Declarations) (a b c p q r : Value) :=
  (Le d a p → Le d b q → Le d c r) ∧ (Le d p a → Le d q b → Le d r c)

theorem compare (d) (l : Family x a b c) (h : Family x p q r) : Both d a b c p q r := by
  induction l generalizing p q r with
  | hole =>
    cases h <;> simp [Both,Le,Center.refl]
    rename_i u
    cases u <;> simp
  | any =>
    cases h <;> simp [Both,Le]
  | atom u =>
    cases h <;> simp [Both,Le]
    cases u <;> simp
  | app k f ih =>
    cases h with
    | app j g =>
      have sub := ih g
      by_cases e : k = j
      · subst j
        cases m : d k <;> simp only [Both,Le,m,true_and]
        · exact sub
        · exact And.symm sub
        · constructor
          · intro h1 h2
            exact Center.antisymm (sub.1 (h1 ▸ Center.refl d _) (h2 ▸ Center.refl d _))
              (sub.2 (h1 ▸ Center.refl d _) (h2 ▸ Center.refl d _))
          · intro h1 h2
            exact Center.antisymm (sub.2 (h1 ▸ Center.refl d _) (h2 ▸ Center.refl d _))
              (sub.1 (h1 ▸ Center.refl d _) (h2 ▸ Center.refl d _))
      · simp [Both,Le,e,Ne.symm e]
    | _ => simp [Both,Le]
  | arr _ _ dom cod =>
    cases h with
    | arr a b =>
      simp only [Both,Le]
      exact ⟨fun i j => ⟨(dom a).2 i.1 j.1,(cod b).1 i.2 j.2⟩,
        fun i j => ⟨(dom a).1 i.1 j.1,(cod b).2 i.2 j.2⟩⟩
    | _ => simp [Both,Le]

theorem two (d ρ i) (a b : Term) :
    (Le d (eval (vary ρ i (.atom .int)) a) (eval (vary ρ i (.atom .int)) b) ∧
     Le d (eval (vary ρ i (.atom .str)) a) (eval (vary ρ i (.atom .str)) b)) ↔
      ∀ x, Le d (eval (vary ρ i x) a) (eval (vary ρ i x) b) :=
  ⟨fun ok z => (compare d (evaluated ρ i z a) (evaluated ρ i z b)).1 ok.1 ok.2,
    fun all => ⟨all _,all _⟩⟩

end Fresh.Effect.Parametric
