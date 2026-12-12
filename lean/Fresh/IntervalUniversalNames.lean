import Fresh.IntervalUniversalTyping

/-! Name parameters by any decidable type. Dense, local indices let a
    signature mention both head parameters and individual child outputs
    without reserving global names or computing bounds on their keys. -/
namespace Fresh.Interval.Universal
open Named (Term Tree Value eval)
variable {α β γ : Type}

def subst (f : α → Tree β) : Tree α → Tree β
  | .var i => f i
  | .atom b => .atom b
  | .any => .any
  | .app k t => .app k (subst f t)
  | .arr a b => .arr (subst f a) (subst f b)

theorem compose (f : α → Tree β) (g : β → Tree γ) (t) :
    subst g (subst f t) = subst (subst g ∘ f) t := by
  induction t <;> simp_all [subst]

theorem subst_eval (σ t) : subst σ t = eval σ t := by
  induction t <;> simp_all [subst,eval]

def names : Tree α → List α
  | .var i => [i]
  | .app _ a => names a
  | .arr a b => names a ++ names b
  | _ => []

theorem depends {f g : α → Tree β} (t) (eq : ∀ i ∈ names t, f i = g i) :
    subst f t = subst g t := by
  induction t with
  | var i => exact eq _ List.mem_cons_self
  | app k t ih => rw [subst,subst,ih eq]
  | arr a b ha hb =>
    rw [names,List.forall_mem_append] at eq
    rw [subst,subst,ha eq.1,hb eq.2]
  | _ => rfl

variable [DecidableEq α]

private theorem found {xs : List α} {i} (mem : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : i = a
    · subst a; simp
    · rw [List.idxOf_cons,ite_eq_right (mt eq_of_beq (Ne.symm eq)),List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

def number (xs : List α) (t : Tree α) : Term := subst (fun i => .var (xs.idxOf i)) t

theorem number_exact (xs : List α) (ρ t) :
    eval ρ (number xs t) = subst (fun i => ρ (xs.idxOf i)) t := by
  rw [← subst_eval,number,compose]
  rfl

def named (d : Center.Declarations) (Γ : List (Tree α)) (e : LetPoly.Expr) (t : Tree α) :=
  let xs := names t ++ Γ.flatMap names
  verifies d (Γ.map (number xs)) e (number xs t)

theorem named_exact (d Γ e) (t : Tree α) :
    named d Γ e t = true ↔ ∀ σ : α → Value,
      LetPoly.Typing d ((Γ.map (subst σ)).map LetPoly.mono) e (subst σ t) := by
  let xs := names t ++ Γ.flatMap names
  simp only [named,verifies_exact,assumptions,List.map_map,Function.comp_def,number_exact]
  constructor
  · intro h σ
    let ρ : Named.Env := fun i => (xs[i]?.map σ).getD .any
    have same (i) (m : i ∈ xs) : ρ (xs.idxOf i) = σ i := by
      simp only [ρ,found m,Option.map_some,Option.getD_some]
    have out := depends t fun i m => same i (List.mem_append_left _ m)
    have env : Γ.map (fun u => LetPoly.mono (subst (fun i => ρ (xs.idxOf i)) u)) =
        Γ.map (fun u => LetPoly.mono (subst σ u)) :=
      List.map_congr_left fun u m => congrArg LetPoly.mono
        (depends u fun i h => same i (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,m,h⟩)))
    rw [← env,← out]
    exact h ρ
  · exact fun h ρ => h (fun i => ρ (xs.idxOf i))

end Fresh.Interval.Universal
