import Fresh.EffectDemand
import Fresh.IntervalUniversalSolver

/-! Share actual value-type centers across all expected arrows.
    Effect conversion generates an obligation alongside the two
    ordinary value inequalities. The arrow order itself is unchanged. -/
namespace Fresh.Effect
namespace Site

structure Use (n : Nat) where
  source : Offer n
  input : Interval.Named.Term
  output : Interval.Named.Term
  expected : Demand n
  domain : Interval.Named.Term
  result : Interval.Named.Term

open Interval
variable {n : Nat}

def Fits (v : Center.Declarations) (ρ : Named.Env) (s : Use n) :=
  Accepts s.source.meaning s.expected.meaning ∧
  Center.Le v (Named.eval ρ s.domain) (Named.eval ρ s.input) ∧
  Center.Le v (Named.eval ρ s.output) (Named.eval ρ s.result)

def Meets (v : Center.Declarations) (base : Center.System) (sites : List (Use n)) (ρ : Named.Env) :=
  Center.Satisfies v base ρ ∧ ∀ s ∈ sites, Fits v ρ s

def bounds (sites : List (Use n)) : Center.System :=
  sites.flatMap fun s => [.le s.domain s.input,.le s.output s.result]

def allowed (sites : List (Use n)) := sites.all fun s => s.source.check s.expected

theorem compile_exact (v base) (sites : List (Use n)) (ρ) :
    (allowed sites = true ∧ Center.Satisfies v (base ++ bounds sites) ρ) ↔ Meets v base sites ρ := by
  simp only [Meets,allowed,List.all_eq_true,Offer.check_exact,Fits,Center.Satisfies,
    List.forall_mem_append,bounds,List.forall_mem_flatMap,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,Center.Meaning]
  constructor
  · exact fun ⟨h,a,b⟩ => ⟨a,fun s m => ⟨h s m,b s m⟩⟩
  · exact fun ⟨a,h⟩ => ⟨fun s m => (h s m).1,a,fun s m => (h s m).2⟩

def solve (v base) (sites : List (Use n)) :=
  if allowed sites then Center.solve v (base ++ bounds sites) else none

theorem solve_sound {v base} {sites : List (Use n)} {ρ} (h : solve v base sites = some ρ) :
    Meets v base sites ρ := by
  unfold solve at h
  split at h
  · exact (compile_exact _ _ _ _).mp ⟨by assumption,Center.solve_sound h⟩
  · contradiction

theorem solve_exact (v base) (sites : List (Use n)) :
    (∃ ρ, solve v base sites = some ρ) ↔ ∃ ρ, Meets v base sites ρ := by
  constructor
  · rintro ⟨_,h⟩; exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨ok,m⟩ := (compile_exact _ _ _ _).mpr h
    rw [solve,ite_eq_left ok,Center.solve_exact]
    exact ⟨ρ,m⟩

def generic (v base) (sites : List (Use n)) (keys : List Nat) :=
  allowed sites && (Interval.Universal.solve v (base ++ bounds sites) keys).isSome

theorem generic_exact (v base) (sites : List (Use n)) (keys) :
    generic v base sites keys = true ↔
      ∀ ρ, ∃ σ, Interval.Universal.Agree keys σ ρ ∧ Meets v base sites σ := by
  simp only [generic,Bool.and_eq_true,Option.isSome_iff_exists,Interval.Universal.solve_exact,
    Interval.Universal.Valid,← compile_exact]
  constructor
  · rintro ⟨ok,h⟩ ρ
    obtain ⟨σ,eq,m⟩ := h ρ
    exact ⟨σ,eq,ok,m⟩
  · intro h
    obtain ⟨_,_,ok,_⟩ := h (fun _ => .any)
    refine ⟨ok,fun ρ => ?_⟩
    obtain ⟨σ,eq,_,sat⟩ := h ρ
    exact ⟨σ,eq,sat⟩

end Site
end Fresh.Effect
