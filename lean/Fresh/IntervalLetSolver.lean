import Fresh.IntervalLetGenerate

/-!
Solve the generated constraints, retaining the full set of expression
types and outer assignments. A later query may constrain the result
(slot zero) and any ambient center (slot i+1) in one problem.
-/
namespace Fresh.Interval.LetPoly
open Named (Value)
open Center (Declarations)

def infer (d : Declarations) (Δ : Bindings) (e : Expr) : Option Formula :=
  generalize d (generate d Δ e)

structure Answer where
  env : Named.Env
  ty : Value

def read (σ : Named.Env) : Answer := ⟨fun i => σ (outer (i+1)), σ (outer 0)⟩

theorem read_exact (σ : Named.Env) :
    weave (push (read σ).ty (read σ).env) (σ ∘ inner) = σ := by
  apply slots
  · intro i; rw [weave_outer]; cases i <;> rfl
  · intro i; rw [weave_inner]; rfl

theorem split_sat (p : Formula) (d) :
    (∃ σ, Center.Satisfies d p.clauses σ) ↔ ∃ ρ t, Offers p d ρ t := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨(read σ).env,(read σ).ty,σ ∘ inner,by rw [read_exact]; exact h⟩
  · rintro ⟨ρ,t,τ,h⟩; exact ⟨_,h⟩

variable {d : Declarations} {Δ : Bindings} {e : Expr} {p : Formula}

theorem infer_exact (ok : infer d Δ e = some p) (ρ t) :
    Offers p d ρ t ↔ Typing d (interpret d Δ ρ) e t :=
  (exists_congr fun _ => generalize_exact ok _).trans (generate_exact _ _ _ _ _)

theorem rejection (d Δ e) :
    infer d Δ e = none ↔ ¬ ∃ ρ t, Typing d (interpret d Δ ρ) e t := by
  simp only [infer,generalize_rejection,split_sat,generate_exact]

/-- No premise about existence of a solution or bounds on the types. -/
theorem principal (d Δ e ρ t) :
    (∃ p, infer d Δ e = some p ∧ Offers p d ρ t) ↔ Typing d (interpret d Δ ρ) e t := by
  constructor
  · rintro ⟨p,h,adm⟩; exact (infer_exact h _ _).mp adm
  · intro ty
    cases h : infer d Δ e with
    | none => exact False.elim ((rejection _ _ _).mp h ⟨ρ,t,ty⟩)
    | some p => exact ⟨p,rfl,(infer_exact h _ _).mpr ty⟩

theorem intervals {p} (ok : infer d Δ e = some p) :
    ∀ c ∈ p.clauses, ∃ i lo hi, c = .within i lo hi := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  intro c m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨i,_,_,rfl⟩

def query (d : Declarations) (p : Formula) (req : Center.System) : Option Answer :=
  (Center.solve d (p.both (.free req)).clauses).map read

def solve (d : Declarations) (Δ : Bindings) (e : Expr) (req : Center.System) :=
  query d (generate d Δ e) req

def Meets (d : Declarations) (Δ : Bindings) (e : Expr) (req : Center.System)
    (ρ : Named.Env) (t : Value) :=
  Typing d (interpret d Δ ρ) e t ∧ Center.Satisfies d req (push t ρ)

private theorem checked (d p req ρ t) :
    Offers (p.both (.free req)) d ρ t ↔
      Offers p d ρ t ∧ Center.Satisfies d req (push t ρ) := by
  simp only [Offers,Formula.both_exact,Formula.free_exact]

private theorem query_ok {req a} (ok : query d p req = some a) :
    Offers p d a.env a.ty ∧ Center.Satisfies d req (push a.ty a.env) := by
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (checked _ _ _ _ _).mp ⟨σ ∘ inner,by rw [read_exact]; exact Center.solve_sound h⟩

private theorem query_iff (d p req) :
    (∃ a, query d p req = some a) ↔
      ∃ ρ t, Offers p d ρ t ∧ Center.Satisfies d req (push t ρ) := by
  simp only [← checked,← split_sat,← Center.solve_exact,← Option.isSome_iff_exists,query,
    Option.isSome_map]

theorem solve_sound {req a} (ok : solve d Δ e req = some a) :
    Meets d Δ e req a.env a.ty :=
  (query_ok ok).imp_left (generate_exact _ _ _ _ _).mp

theorem solve_exact (d Δ e req) :
    (∃ a, solve d Δ e req = some a) ↔ ∃ ρ t, Meets d Δ e req ρ t := by
  simp only [solve,query_iff,generate_exact,Meets]

theorem solve_rejection (d Δ e req) :
    solve d Δ e req = none ↔ ¬ ∃ ρ t, Meets d Δ e req ρ t := by
  rw [← solve_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

theorem query_sound (ok : infer d Δ e = some p) {req a} (h : query d p req = some a) :
    Meets d Δ e req a.env a.ty :=
  (query_ok h).imp_left (infer_exact ok _ _).mp

theorem query_exact (ok : infer d Δ e = some p) (req) :
    (∃ a, query d p req = some a) ↔ ∃ ρ t, Meets d Δ e req ρ t := by
  simp only [query_iff,infer_exact ok,Meets]

end Fresh.Interval.LetPoly
