import Fresh.IntervalWhereCatalog

/-! Principal results for demands and let bodies against a typing
    judgment that requires explicit recursive dictionary derivations. -/
namespace Fresh.Interval.Where
open Scc Scc.Constrained
open Named (Term eval)

structure Demand where
  name : Nat
  ty : Term
  world : World

def Demand.request (q : Demand) : Request := ⟨q.name,q.ty,q.world.catalog⟩

def Valid (qs : List Demand) := ∀ q ∈ qs, q.world.registry.Valid

def check (qs : List Demand) := qs.all (fun q => q.world.registry.check)

theorem check_exact (qs) : check qs = true ↔ Valid qs := by
  simp only [check,Valid,List.all_eq_true,Registry.check_exact]

def solve (g : Group) (sc : Scopes) (qs : List Demand) :=
  if check qs then Constrained.solve g sc (qs.map Demand.request) else none

def Meets (g : Group) (sc : Scopes) (qs : List Demand) (ρ : Named.Env) :=
  Valid qs ∧ ∃ s, Resolves g sc {} g.dots s ∧ Direct.Valid g s ρ ∧
    ∀ q ∈ qs, ∃ t, q.world.Instance g s q.name ρ t ∧
      Center.Le g.variance t (eval ρ q.ty)

theorem meets_exact (g sc qs ρ) :
    (Valid qs ∧ Direct.Meets g sc (qs.map Demand.request) ρ) ↔ Meets g sc qs ρ := by
  simp only [Meets,Direct.Meets,List.forall_mem_map,Demand.request,World.instance_exact]

theorem principal (g sc qs ρ) :
    (Valid qs ∧ ∃ x, Constrained.infer g sc = some x ∧
      Family.Sat (x.query (qs.map Demand.request)) x.variance ρ) ↔ Meets g sc qs ρ := by
  rw [Direct.principal,meets_exact]

theorem solve_sound {g sc qs ρ} (run : solve g sc qs = some ρ) : Meets g sc qs ρ := by
  unfold solve at run
  split at run
  · rename_i ok
    exact (meets_exact _ _ _ _).mp ⟨(check_exact _).mp ok,Direct.solve_sound run⟩
  · contradiction

theorem solve_exact (g sc qs) :
    (∃ ρ, solve g sc qs = some ρ) ↔ ∃ ρ, Meets g sc qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨ok,m⟩ := (meets_exact _ _ _ _).mpr h
    simp only [solve,(check_exact _).mpr ok,ite_true]
    exact (Direct.solve_exact _ _ _).mpr ⟨_,m⟩

theorem solve_rejection (g sc qs) :
    solve g sc qs = none ↔ ¬ ∃ ρ, Meets g sc qs ρ := by
  rw [← solve_exact]
  cases solve g sc qs <;> simp

def inferBody (g : Group) (sc : Scopes) (w : World) (e : LetPoly.Expr) :=
  if w.registry.check then Constrained.inferBody g sc w.catalog e else none

def Typable (g : Group) (sc : Scopes) (w : World) (e : LetPoly.Expr)
    (ρ : Named.Env) (t : Named.Value) :=
  w.registry.Valid ∧ ∃ s, Resolves g sc {} g.dots s ∧ Direct.Valid g s ρ ∧
    LetPoly.Typing g.variance (g.names.map fun i => w.Instance g s i ρ) e t

theorem body_principal (g sc w e ρ t) :
    (∃ xs, inferBody g sc w e = some xs ∧ Family.Gives xs g.variance ρ t) ↔
      Typable g sc w e ρ t := by
  have h := Direct.body_principal g sc w.catalog e ρ t
  simp only [Direct.Typable,World.instance_exact] at h
  unfold inferBody Typable
  split
  · rename_i ok
    rw [h, and_iff_right (w.registry.check_exact.mp ok)]
  · rename_i bad
    simp [mt w.registry.check_exact.mpr bad]

theorem body_rejection (g sc w e) :
    inferBody g sc w e = none ↔ ¬ ∃ ρ t, Typable g sc w e ρ t := by
  unfold inferBody Typable
  split
  · rename_i ok
    simp only [Direct.body_rejection,Direct.Typable,World.instance_exact,
      w.registry.check_exact.mp ok,true_and]
  · rename_i bad
    simp [mt w.registry.check_exact.mpr bad]

end Fresh.Interval.Where
