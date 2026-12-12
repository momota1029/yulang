import Fresh.IntervalLetBounds

/-!
Generate one reusable scheme per subexpression. The RHS of a
polymorphic let is checked independently of all uses, including when
the body ignores the binding. A computed RHS instead supplies one slot
that is visible in every occurrence in the body.
-/
namespace Fresh.Interval.LetPoly
open Named (Value eval)

/-- Select one offered type u and allow it to widen to the target t.
    Inside hide the first two outer positions are u and t. -/
def use (p : Formula) : Formula :=
  ((shift p).both (.free [.le (.var 0) (.var 1)])).hide

def lookup (Δ : Bindings) (i : Nat) : Formula :=
  match Δ[i]? with
  | none => reject
  | some p => use p

/-- Under the two binders the positions are result, input, target,
    followed by the original environment. -/
def lambda (b : Formula) : Formula :=
  ((b.pull (push 0 (push 1 (fun i => i+3)))).both
    (.free [.le (.arr (.var 1) (.var 0)) (.var 2)])).hide.hide

def applyFn (f x : Formula) : Formula :=
  let fn := atTerm f (.arr (.var 1) (.var 0)) (fun i => i+3)
  let arg := x.pull (push 1 (fun i => i+3))
  (fn.both (arg.both (.free [.le (.var 0) (.var 2)]))).hide.hide

def valueLet (rhs body : Formula) : Formula :=
  (rhs.hide.pull Nat.succ).both body

def monoLet (rhs body : Formula) : Formula :=
  ((shift rhs).both (body.pull (push 1 (push 0 (fun i => i+2))))).hide

def generate (d : Center.Declarations) (Δ : Bindings) : Expr → Formula
  | .var i => lookup Δ i
  | .lit b => .free [.le (.atom b) (.var 0)]
  | .lam b => lambda (generate d (enter Δ) b)
  | .app f x => applyFn (generate d Δ f) (generate d Δ x)
  | .bind e b =>
    let raw := generate d Δ e
    if e.isValue then
      let rhs := save d raw
      valueLet rhs (generate d (rhs :: Δ) b)
    else monoLet raw (generate d (enter Δ) b)

theorem use_exact (p d ρ t) :
    Offers (use p) d ρ t ↔ ∃ u, Offers p d ρ u ∧ Center.Le d u t := by
  unfold use Offers
  rw [Formula.hide_exact]
  apply exists_congr
  intro u
  rw [Formula.both_exact,Formula.free_exact]
  change (Offers (shift p) d (push t ρ) u ∧ _) ↔ _
  rw [shift_exact]
  simp only [Center.Satisfies,List.forall_mem_singleton,Center.Meaning]
  rfl

theorem lookup_exact (d Δ i ρ t) :
    Offers (lookup Δ i) d ρ t ↔ Typing d (interpret d Δ ρ) (.var i) t := by
  rw [lookup,Typing,interpret,List.getElem?_map]
  cases h : Δ[i]? with
  | none =>
    letI : Nonempty (Value → Prop) := ⟨fun _ => False⟩
    simp [Offers,reject,Formula.free_exact,Center.Satisfies,Center.Meaning,eval,Center.Le]
  | some p => simp [use_exact]

theorem lambda_exact (b d ρ t) :
    Offers (lambda b) d ρ t ↔
      ∃ a r, Offers b d (push a ρ) r ∧ Center.Le d (.arr a r) t := by
  simp only [Offers,lambda,Formula.hide_exact,Formula.both_exact,Formula.pull_exact,
    Formula.free_exact,Center.Satisfies,List.forall_mem_singleton,Center.Meaning]
  apply exists_congr; intro a
  apply exists_congr; intro r
  have eq : push r (push a (push t ρ)) ∘ push 0 (push 1 (fun i => i+3)) =
      push r (push a ρ) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [eq]
  rfl

theorem applyFn_exact (f x d ρ t) :
    Offers (applyFn f x) d ρ t ↔
      ∃ a r, Offers f d ρ (.arr a r) ∧ Offers x d ρ a ∧ Center.Le d r t := by
  simp only [Offers,applyFn,Formula.hide_exact,Formula.both_exact,atTerm_exact,
    Formula.pull_exact,Formula.free_exact,Center.Satisfies,List.forall_mem_singleton,
    Center.Meaning]
  apply exists_congr; intro a
  apply exists_congr; intro r
  have eq : push r (push a (push t ρ)) ∘ push 1 (fun i => i+3) = push a ρ := by
    funext i; cases i <;> rfl
  rw [eq]
  rfl

theorem valueLet_exact (rhs body d ρ t) :
    Offers (valueLet rhs body) d ρ t ↔ (∃ a, Offers rhs d ρ a) ∧ Offers body d ρ t := by
  simp only [Offers,valueLet,Formula.both_exact,Formula.pull_exact,Formula.hide_exact]
  rfl

theorem monoLet_exact (rhs body d ρ t) :
    Offers (monoLet rhs body) d ρ t ↔
      ∃ a, Offers rhs d ρ a ∧ Offers body d (push a ρ) t := by
  unfold Offers monoLet
  rw [Formula.hide_exact]
  apply exists_congr; intro a
  rw [Formula.both_exact,Formula.pull_exact]
  have eq : push a (push t ρ) ∘ push 1 (push 0 (fun i => i+2)) = push t (push a ρ) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [eq]
  exact and_congr (shift_exact _ _ _ _ _) Iff.rfl

theorem generate_exact (d Δ e ρ t) :
    Offers (generate d Δ e) d ρ t ↔ Typing d (interpret d Δ ρ) e t := by
  induction e generalizing Δ ρ t with
  | var => exact lookup_exact _ _ _ _ _
  | lit =>
    simp only [generate,Offers,Formula.free_exact,Center.Satisfies,List.forall_mem_singleton,
      Center.Meaning,Typing]; rfl
  | lam b ih => simp only [generate,lambda_exact,Typing,ih,enter_exact]
  | app f x hf hx => simp only [generate,applyFn_exact,Typing,hf,hx]
  | bind e b he hb =>
    rw [generate]
    cases h : e.isValue with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,monoLet_exact,he,hb,enter_exact,computed_let h]
    | true =>
      have rhs (u) : Offers (save d (generate d Δ e)) d ρ u ↔ Typing d (interpret d Δ ρ) e u :=
        (save_exact _ _ _).trans (he Δ ρ u)
      have eq : interpret d (save d (generate d Δ e) :: Δ) ρ =
          Typing d (interpret d Δ ρ) e :: interpret d Δ ρ := by
        simp only [interpret,List.map_cons,List.cons.injEq,and_true]
        funext u; exact propext (rhs u)
      simp only [↓reduceIte,valueLet_exact,rhs,hb,eq,value_let h]

end Fresh.Interval.LetPoly
