import Fresh.IntervalUniversalSolver

/-! Signature checking for the pure expression language, including
    let-polymorphism. Free types in the context and result are rigid.
    Existential witnesses in each scheme stay local to that use. -/
namespace Fresh.Interval.Universal
open Named (Term Value eval)
open LetPoly (Entry)

def obligation (d : Center.Declarations) (Γ : List Entry) (e : LetPoly.Expr) (t : Term) :=
  LetPoly.atTerm (LetPoly.generate d (Γ.map Entry.emit) e) t id

theorem obligation_exact (d Γ e t ρ) :
    (obligation d Γ e t).Sat d ρ ↔ LetPoly.Typing d (LetPoly.context d Γ ρ) e (eval ρ t) := by
  rw [obligation,LetPoly.atTerm_exact,LetPoly.generate_exact,LetPoly.context_exact]
  rfl

def accepts (d Γ e t) := check d (obligation d Γ e t)

theorem accepts_exact (d Γ e t) :
    accepts d Γ e t = true ↔ ∀ ρ, LetPoly.Typing d (LetPoly.context d Γ ρ) e (eval ρ t) := by
  simp only [accepts,formula_exact,obligation_exact]

def assumptions (Γ : List Term) (ρ : Named.Env) :=
  (Γ.map (eval ρ)).map LetPoly.mono

def verifies (d : Center.Declarations) (Γ : List Term) (e : LetPoly.Expr) (t : Term) :=
  accepts d (Γ.map Entry.fixed) e t

theorem fixed_context (d Γ ρ) :
    LetPoly.context d (Γ.map Entry.fixed) ρ = assumptions Γ ρ := by
  simp only [assumptions,LetPoly.context,List.map_map]
  rfl

theorem verifies_exact (d Γ e t) :
    verifies d Γ e t = true ↔ ∀ ρ, LetPoly.Typing d (assumptions Γ ρ) e (eval ρ t) := by
  simp only [verifies,accepts_exact,fixed_context]

end Fresh.Interval.Universal
