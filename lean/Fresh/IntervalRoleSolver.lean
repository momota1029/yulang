import Fresh.IntervalRoleDirect

/-!
End-to-end statements against direct evaluation of role signatures.
Resolution fixes identities and signatures. The typing side uses only
the original program bounds, method calls, and direct role judgments.
-/
namespace Fresh.Interval.Scc.Constrained.Direct
open Named (eval)

def Meets (g : Group) (sc : Scopes) (qs : List Request) (ρ : Named.Env) :=
  ∃ s, Resolves g sc {} g.dots s ∧ Valid g s ρ ∧
    ∀ q ∈ qs, ∃ t, Instance g s (some q.catalog) q.name ρ t ∧
      Center.Le g.variance t (eval ρ q.ty)

def Typable (g : Group) (sc : Scopes) (cat : Catalog) (e : LetPoly.Expr)
    (ρ : Named.Env) (t : Named.Value) :=
  ∃ s, Resolves g sc {} g.dots s ∧ Valid g s ρ ∧
    LetPoly.Typing g.variance (g.names.map fun i => Instance g s (some cat) i ρ) e t

theorem meets_exact (g sc qs ρ) : Constrained.Meets g sc qs ρ ↔ Meets g sc qs ρ := by
  apply exists_congr
  intro s
  apply and_congr_right
  intro steps
  simp only [valid_exact steps,instance_exact steps]
  rfl

theorem rejection (g sc) :
    infer g sc = none ↔ ¬ ∃ s ρ, Resolves g sc {} g.dots s ∧ Valid g s ρ := by
  rw [Constrained.rejection]
  apply not_congr
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun h => valid_exact h _

theorem offers {g sc x} (run : infer g sc = some x) (mode i ρ t) :
    (x.get i).Offers x.variance mode ρ t ↔ Instance g x.selection mode i ρ t := by
  rw [Constrained.instance_exact run,instance_exact ((infer_exact _ _ _).mp run).1]

theorem principal (g sc qs ρ) :
    (∃ x, infer g sc = some x ∧ Family.Sat (x.query qs) x.variance ρ) ↔
      Meets g sc qs ρ := by
  rw [Constrained.principal,meets_exact]

theorem solve_sound {g sc qs ρ} (run : solve g sc qs = some ρ) : Meets g sc qs ρ :=
  (meets_exact _ _ _ _).mp (Constrained.solve_sound run)

theorem solve_exact (g sc qs) :
    (∃ ρ, solve g sc qs = some ρ) ↔ ∃ ρ, Meets g sc qs ρ := by
  simp only [Constrained.solve_exact,meets_exact]

theorem solve_rejection (g sc qs) :
    solve g sc qs = none ↔ ¬ ∃ ρ, Meets g sc qs ρ := by
  simp only [Constrained.solve_rejection,meets_exact]

theorem typable_exact (g sc cat e ρ t) :
    Constrained.Typable g sc cat e ρ t ↔ Typable g sc cat e ρ t := by
  apply exists_congr
  intro s
  apply and_congr_right
  intro steps
  have same : Constrained.Instance (s.program g) s.guards (some cat) =
      Instance g s (some cat) := by
    funext i σ u
    exact propext (instance_exact steps _ i σ u)
  simp only [valid_exact steps,same]

theorem body_principal (g sc cat e ρ t) :
    (∃ xs, inferBody g sc cat e = some xs ∧ Family.Gives xs g.variance ρ t) ↔
      Typable g sc cat e ρ t := by
  rw [Constrained.body_principal,typable_exact]

theorem body_rejection (g sc cat e) :
    inferBody g sc cat e = none ↔ ¬ ∃ ρ t, Typable g sc cat e ρ t := by
  simp only [Constrained.body_rejection,typable_exact]

end Fresh.Interval.Scc.Constrained.Direct
