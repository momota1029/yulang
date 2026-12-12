import Fresh.IntervalLetSolver

/-!
Test an exact instance with a fixed outer environment. Expand the bounds
before substitution because a center can itself be an outer slot.
Only the private centers remain for the solver to choose.
-/
namespace Fresh.Interval.LetPoly
open Named (Value Term eval)

def literal : Value → Term
  | .var i => i.elim
  | .any => .any
  | .atom b => .atom b
  | .app k t => .app k (literal t)
  | .arr a b => .arr (literal a) (literal b)

theorem eval_literal (τ : Named.Env) (u) : eval τ (literal u) = u := by
  induction u with
  | var i => exact i.elim
  | _ => simp_all [literal,eval]

private def fill (ρ : Named.Env) : Term → Term
  | .var i => weave (literal ∘ ρ) Named.Tree.var i
  | .any => .any
  | .atom b => .atom b
  | .app k t => .app k (fill ρ t)
  | .arr a b => .arr (fill ρ a) (fill ρ b)

private theorem eval_fill (ρ τ : Named.Env) (t) :
    eval τ (fill ρ t) = eval (weave ρ τ) t := by
  induction t with
  | var i =>
    simp only [fill,eval,weave]
    split <;> simp [eval_literal,eval]
  | _ => simp_all [fill,eval]

def specialize (p : Formula) (ρ : Named.Env) : Center.System :=
  (p.clauses.flatMap Center.expand).map fun (a,b) => .le (fill ρ a) (fill ρ b)

theorem specialize_exact (p d ρ τ) :
    Center.Satisfies d (specialize p ρ) τ ↔ Center.Satisfies d p.clauses (weave ρ τ) := by
  simp only [specialize,Center.Satisfies,List.forall_mem_map,Center.Meaning,eval_fill,
    List.forall_mem_flatMap,Center.expand_exact]

def admits (p : Formula) (d : Center.Declarations) (ρ : Named.Env) (t : Value) :=
  (Center.solve d (specialize p (push t ρ))).isSome

theorem admits_exact (p d ρ t) : admits p d ρ t = true ↔ Offers p d ρ t := by
  simp only [admits,Option.isSome_iff_exists,Center.solve_exact,specialize_exact,Offers,Formula.Sat]

end Fresh.Interval.LetPoly
