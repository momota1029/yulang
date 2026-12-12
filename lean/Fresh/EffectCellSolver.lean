import Fresh.EffectStorage

/-! Allocate a state center without fixing its value. The generated
    interval table retains every admissible substitution, including
    constraints on the center that arrive after inference. -/
namespace Fresh.Effect
open Interval
open Interval.Scc.Constrained (after lt_after vars vars_exact mentions)
open Named (Value eval)

structure StateProblem where
  bounds : Parameter
  base : Center.System
  reserved : List Nat := []

namespace StateProblem
variable (q : StateProblem)

def names := q.reserved ++ q.base.flatMap mentions ++ Universal.support q.base ++
  (q.bounds.lower ++ q.bounds.upper).flatMap vars

def center := after q.names

theorem fresh {i} (m : i ∈ q.names) : i < q.center := lt_after m

def system := q.base ++ (Use.store q.center).generate q.bounds

def infer (v : Center.Declarations) := Center.infer v q.system

/-- An arbitrary proposed storage type, without allocating a variable. -/
def Fits (v : Center.Declarations) (ρ : Substitution) (t : Value) :=
  Center.Satisfies v q.base ρ ∧
  (∀ l ∈ q.bounds.lower, Center.Le v (eval ρ l) t) ∧
  (∀ u ∈ q.bounds.upper, Center.Le v t (eval ρ u))

theorem system_exact (v ρ) :
    Center.Satisfies v q.system ρ ↔ q.Fits v ρ (ρ q.center) := by
  simp only [system,Use.generate,Center.Satisfies,List.forall_mem_append,
    List.forall_mem_singleton,Center.Meaning,Center.Holds,Fits]

/-- Any admissible type can be installed without changing any old name. -/
theorem allocate_exact (v ρ t) :
    q.Fits v ρ t ↔ ∃ σ, (∀ j, j ≠ q.center → σ j = ρ j) ∧
      σ q.center = t ∧ Center.Satisfies v q.system σ := by
  have move (σ τ : Substitution) (same : ∀ j, j ≠ q.center → σ j = τ j)
      (ok : q.Fits v σ t) : q.Fits v τ t := by
    have agree (j) (m : j ∈ q.names) := same j (Nat.ne_of_lt (q.fresh m))
    simp only [names,List.forall_mem_append,List.forall_mem_flatMap] at agree
    refine ⟨Universal.transport ok.1 agree.1.2,?_,?_⟩
    · intro a m
      rw [← vars_exact a (agree.2.1 a m)]
      exact ok.2.1 a m
    · intro b m
      rw [← vars_exact b (agree.2.2 b m)]
      exact ok.2.2 b m
  constructor
  · intro ok
    let σ := fun j => if j = q.center then t else ρ j
    have eq : ∀ j, j ≠ q.center → σ j = ρ j := fun _ h => ite_eq_right h
    have atCenter : σ q.center = t := ite_eq_left rfl
    refine ⟨σ,eq,atCenter,?_⟩
    rw [q.system_exact,atCenter]
    exact move _ _ (fun j h => (eq j h).symm) ok
  · rintro ⟨σ,same,e,ok⟩
    rw [q.system_exact,e] at ok
    exact move _ _ same ok

theorem principal (v ρ) :
    (∃ out, q.infer v = some out ∧ Center.Admits v out ρ) ↔ q.Fits v ρ (ρ q.center) :=
  (Center.principal v q.system ρ).trans (q.system_exact _ _)

theorem extend_exact {v out} (ok : q.infer v = some out) (extra) :
    (∃ ρ, Center.extend v out extra = some ρ) ↔
      ∃ ρ, q.Fits v ρ (ρ q.center) ∧ Center.Satisfies v extra ρ := by
  rw [Center.extend_exact ok]
  simp only [← system_exact,Center.Satisfies,List.forall_mem_append]

/-- With one write and one read, existence of a common center
    reduces to the subtype relation between the endpoints. -/
theorem one_each (a c base reserved v ρ) :
    let q : StateProblem := ⟨(Parameter.put a).merge (Parameter.get c),base,reserved⟩
    (∃ t, q.Fits v ρ t) ↔ Center.Satisfies v base ρ ∧ Center.Le v (eval ρ a) (eval ρ c) := by
  simp only [Fits,Parameter.put,Parameter.get,Parameter.merge,List.append_nil,List.nil_append,
    List.forall_mem_singleton]
  constructor
  · rintro ⟨_,h,l,r⟩; exact ⟨h,Center.trans l r⟩
  · exact fun ⟨h,le⟩ => ⟨_,h,Center.refl _ _,le⟩

end StateProblem

def Groups.names (r : Groups n) :=
  (r.support.flatMap fun p => (r.slot p).flatMap fun u => u.args.flatMap vars) ++
    (r.arms.flatMap fun arm => arm.instances.flatMap fun ts => ts.flatMap vars)


namespace Cell
variable {a : Shape} (s : Cell)

/-- Inspect the action before subtracting either operation. Only
    requests visible at the outermost handler reach this instance. -/
def problem (p : Plan [] a) (base : Center.System) (reserved : List Nat) : StateProblem :=
  ⟨s.interval p.rows (home p.sites),base,p.rows.names ++ reserved⟩

theorem fresh_for_row (p : Plan [] a) (base reserved) {j} (m : j ∈ p.rows.names) :
    j < (s.problem p base reserved).center := by
  apply StateProblem.fresh
  simp only [StateProblem.names,problem,List.mem_append]
  exact .inl (.inl (.inl (.inl m)))

def prepare (e : Source [] a) (base : Center.System) (reserved : List Nat) : Option StateProblem :=
  e.lower.map fun p => s.problem p base reserved

theorem problem_exact (p : Plan [] a) (base reserved v ρ) :
    let q := s.problem p base reserved
    (∃ out, q.infer v = some out ∧ Center.Admits v out ρ) ↔
      Center.Satisfies v base ρ ∧ s.Fits p.rows (home _) q.center v ρ := by
  simp only [StateProblem.principal,← interval_exact,← Parameter.stores_exact,
    StateProblem.Fits,problem,Center.Holds]

theorem prepared {e : Source [] a} {base reserved q v out ρ}
    (ok : s.prepare e base reserved = some q)
    (run : q.infer v = some out) (adm : Center.Admits v out ρ) :
    ∃ p, e.lower = some p ∧ Center.Satisfies v base ρ ∧
      s.Fits p.rows (home _) q.center v ρ ∧
      p.execute.Fits (denotes p.rows.events) (Models a p.summary.2) := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨b,cell⟩ := (s.problem_exact p base reserved v ρ).mp ⟨out,run,adm⟩
  exact ⟨p,h,b,cell,p.concrete⟩

end Cell
end Fresh.Effect
