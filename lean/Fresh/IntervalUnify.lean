import Fresh.IntervalUnifyReduce

/-! Finite-tree unification for universally quantified implications.
    Every ground solution factors through the computed substitution,
    and every instance of that substitution is a solution. -/
namespace Fresh.Interval.Unify
open Named (Tree Value)
open Universal (subst names)

variable {α : Type}

def Result (es : Equations α) : Option (α → Tree α) → Prop
  | none => ∀ σ, ¬ Solution es σ
  | some f => (∀ σ, Solution es (subst σ ∘ f)) ∧ ∀ σ, Solution es σ → subst σ ∘ f = σ

def support (es : Equations α) := es.flatMap fun e => names e.1 ++ names e.2

theorem support_exact (es : Equations α) : Scoped (support es) es := by
  intro e m
  exact ⟨fun i h => List.mem_flatMap.mpr ⟨e,m,List.mem_append_left _ h⟩,
    fun i h => List.mem_flatMap.mpr ⟨e,m,List.mem_append_right _ h⟩⟩

variable [DecidableEq α]

def go : Nat → Equations α → Option (α → Tree α)
  | 0, _ => none
  | n+1, es =>
    match scan es with
    | .done => some Tree.var
    | .clash => none
    | .bind i t =>
      if i ∈ names t then none
      else (go n (reduce i t es)).map fun f => subst f ∘ replace i t

def unify (es : Equations α) := go ((support es).length+1) es

theorem go_exact {es : Equations α} {xs n} (h : Scoped xs es) (le : xs.length < n) :
    Result es (go n es) := by
  induction n generalizing xs es with
  | zero => exact False.elim (Nat.not_lt_zero _ le)
  | succ n ih =>
    have step := scan_exact h
    rw [go]
    cases e : scan es <;> rw [e] at step
    · exact ⟨fun σ => step σ,fun _ _ => rfl⟩
    · exact step
    · rename_i i t
      obtain ⟨mem,scope,ne,eq⟩ := step
      dsimp only
      split
      · rename_i occurs
        intro σ sol
        have lt := (occurrence occurs σ).resolve_left ne
        rw [← eq σ sol] at lt
        exact Nat.lt_irrefl _ lt
      · rename_i fresh
        have smaller := ih (reduce_scope scope fresh h)
          (Nat.lt_of_lt_of_le (shorter mem) (Nat.le_of_lt_succ le))
        have back (σ) (sol : Solution es σ) : Solution (reduce i t es) σ := by
          rw [reduce_exact,replace_fixed (eq σ sol)]
          exact sol
        cases sub : go n (reduce i t es) <;> rw [sub] at smaller
        · exact fun σ sol => smaller σ (back σ sol)
        · rename_i f
          have comp (σ : α → Value) :
              subst σ ∘ (subst f ∘ replace i t) = subst (subst σ ∘ f) ∘ replace i t :=
            funext fun _ => Universal.compose _ _ _
          constructor
          · intro σ
            rw [comp,← reduce_exact]
            exact smaller.1 σ
          · intro σ sol
            rw [comp,smaller.2 σ (back σ sol),replace_fixed (eq σ sol)]

theorem unify_exact (es : Equations α) : Result es (unify es) :=
  go_exact (support_exact _) (Nat.lt_succ_self _)

theorem principal {es : Equations α} {f} (ok : unify es = some f) (σ) :
    Solution es σ ↔ ∃ τ, σ = subst τ ∘ f := by
  have h := unify_exact es
  rw [ok] at h
  constructor
  · exact fun sol => ⟨_,(h.2 σ sol).symm⟩
  · rintro ⟨τ,rfl⟩
    exact h.1 τ

theorem rejection (es : Equations α) : unify es = none ↔ ¬ ∃ σ, Solution es σ := by
  have h := unify_exact es
  cases eq : unify es <;> rw [eq] at h
  · exact ⟨fun _ ⟨σ,s⟩ => h σ s,fun _ => rfl⟩
  · exact ⟨fun e => by contradiction,fun bad => False.elim (bad ⟨_,h.1 (fun _ => .any)⟩)⟩

def under (es : Equations α) (d : Center.Declarations) (Γ : List (Tree α))
    (e : LetPoly.Expr) (t : Tree α) :=
  match unify es with
  | none => true
  | some f => Universal.named d (Γ.map (subst f)) e (subst f t)

theorem under_exact (es : Equations α) (d Γ e t) : under es d Γ e t = true ↔
    ∀ σ, Solution es σ →
      LetPoly.Typing d ((Γ.map (subst σ)).map LetPoly.mono) e (subst σ t) := by
  unfold under
  cases ok : unify es with
  | none => exact ⟨fun _ σ s => False.elim ((rejection es).mp ok ⟨σ,s⟩),fun _ => rfl⟩
  | some f =>
    simp only [Universal.named_exact,List.map_map,Function.comp_def,Universal.compose]
    constructor
    · intro all σ sol
      obtain ⟨τ,rfl⟩ := (principal ok σ).mp sol
      exact all τ
    · intro all τ
      exact all _ ((principal ok _).mpr ⟨τ,rfl⟩)

end Fresh.Interval.Unify
