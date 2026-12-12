import Fresh.IntervalUniversal

/-! Decide ∀ rigid inputs, ∃ local centers. Successful runs return one
    environment which can be specialized at any input. -/
namespace Fresh.Interval.Universal
open Named (Term Value eval)
open Center (Declarations System)

def Agree (keys : List Nat) (σ ρ : Named.Env) := ∀ i ∈ keys, σ i = ρ i

def Valid (d : Declarations) (cs : System) (keys : List Nat) :=
  ∀ ρ, ∃ σ, Agree keys σ ρ ∧ Center.Satisfies d cs σ

def bind (cs : System) (i : Nat) : Center.Clause :=
  let a : Term := .app (marker (bound cs) i) .any
  .within i [a] [a]

def freeze (cs : System) (keys : List Nat) := keys.map (bind cs) ++ cs

theorem freeze_exact (d cs keys σ) :
    Center.Satisfies d (freeze cs keys) σ ↔
    Agree keys σ (rigid (bound cs)) ∧ Center.Satisfies d cs σ := by
  simp only [freeze,Center.Satisfies,List.forall_mem_append,List.forall_mem_map,bind,
    Center.Meaning,Center.point,Agree,rigid,eval]

def solve (d cs keys) := Center.solve d (freeze cs keys)

def specialize (cs : System) (solution ρ : Named.Env) := replace (bound cs) ρ ∘ solution

theorem solve_sound {d cs keys solution} (h : solve d cs keys = some solution) (ρ) :
    Agree keys (specialize cs solution ρ) ρ ∧ Center.Satisfies d cs (specialize cs solution ρ) := by
  obtain ⟨fixed,sat⟩ := (freeze_exact _ _ _ _).mp (Center.solve_sound h)
  refine ⟨fun i mem => ?_,instantiate sat ρ⟩
  simp only [specialize,Function.comp_apply,fixed i mem,replace_rigid]

theorem solve_exact (d cs keys) : (∃ σ, solve d cs keys = some σ) ↔ Valid d cs keys := by
  constructor
  · rintro ⟨_,ok⟩ ρ
    exact ⟨_,solve_sound ok ρ⟩
  · intro all
    obtain ⟨σ,h⟩ := all (rigid (bound cs))
    exact (Center.solve_exact _ _).mpr ⟨σ,(freeze_exact _ _ _ _).mpr h⟩

theorem rejection (d cs keys) : solve d cs keys = none ↔ ¬ Valid d cs keys := by
  rw [← solve_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

/-- The particular marker assignment returned on rejection has no completion. -/
theorem counterexample {d cs keys} (h : solve d cs keys = none) :
    ¬ ∃ σ, Agree keys σ (rigid (bound cs)) ∧ Center.Satisfies d cs σ := by
  simp only [← freeze_exact]
  exact (Center.rejection _ _).mp h

open LetPoly (Formula outer inner weave)

def parameters (p : Formula) := (support p.clauses).filter (fun i => decide (i % 2 = 0))

def check (d : Declarations) (p : Formula) := (solve d p.clauses (parameters p)).isSome

theorem formula_exact (d p) : check d p = true ↔ ∀ ρ, p.Sat d ρ := by
  rw [check,Option.isSome_iff_exists,solve_exact]
  constructor
  · intro all ρ
    obtain ⟨σ,eq,h⟩ := all (weave ρ ρ)
    refine ⟨σ ∘ inner,transport h ?_⟩
    intro i mem
    by_cases even : i % 2 = 0
    · have step := eq i (List.mem_filter.mpr ⟨mem,decide_eq_true even⟩)
      simp only [weave,even,ite_true] at step ⊢
      exact step
    · have odd : inner (i/2) = i := by unfold inner; omega
      simp only [weave,ite_eq_right even,Function.comp_apply,odd]
  · intro h σ
    obtain ⟨τ,sat⟩ := h (σ ∘ outer)
    refine ⟨_,?_,sat⟩
    intro i m
    have even : i % 2 = 0 := of_decide_eq_true (List.mem_filter.mp m).2
    have e : outer (i/2) = i := by unfold outer; omega
    simp only [weave,even,ite_true,Function.comp_apply,e]

end Fresh.Interval.Universal
