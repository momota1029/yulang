import Fresh.IntervalComponentOrder

/-!
The saved table has a common condition on the ambient assignment.
This checks even unused definitions and keeps separate components
from choosing incompatible types for the same capture.
-/
namespace Fresh.Interval.Scc
open LetPoly (Offers Formula)
open Named (Term eval)

abbrev Requests := List (Nat × Term)

structure Exports where
  variance : Center.Declarations
  get : Nat → Formula
  required : Formula

def Exports.query (x : Exports) (qs : Requests) :=
  x.required.both (conjoin (qs.map fun (i,t) => demand (x.get i) t))

def Exports.solve (x : Exports) (qs : Requests) :=
  (Center.solve x.variance (x.query qs).clauses).map fun σ => σ ∘ LetPoly.outer

theorem Exports.sound {x : Exports} {qs ρ} (h : x.solve qs = some ρ) :
    (x.query qs).Sat x.variance ρ := by
  obtain ⟨σ,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨σ ∘ LetPoly.inner,by rw [LetPoly.unpack]; exact Center.solve_sound ok⟩

theorem Exports.solve_exact (x : Exports) (qs) :
    (∃ ρ, x.solve qs = some ρ) ↔ ∃ ρ, (x.query qs).Sat x.variance ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,sound h⟩
  · rintro ⟨ρ,τ,h⟩
    obtain ⟨σ,ok⟩ := (Center.solve_exact _ _).mpr ⟨_,h⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩

def Exports.validate (x : Exports) : Option Exports :=
  if (Center.solve x.variance x.required.clauses).isSome then some x else none

namespace Program

def publish (p : Program) (cache : Cache) : Exports :=
  let get := p.read cache
  ⟨p.variance,get,conjoin (p.names.eraseDups.map fun i => (get i).hide)⟩

def compile (p : Program) : Exports := p.publish p.schedule

def infer (p : Program) : Option Exports :=
  if p.closed then p.compile.validate else none

def solve (p : Program) (qs : Requests) := p.infer.bind (fun x => x.solve qs)

def Meets (p : Program) (qs : Requests) (ρ : Named.Env) :=
  p.Valid ρ ∧ ∀ q ∈ qs, ∃ t, p.Instance q.1 ρ t ∧ Center.Le p.variance t (eval ρ q.2)

variable {p : Program} {x : Exports} {ρ : Named.Env} {qs : Requests}

theorem required_exact (ok : p.Closed) (ρ) :
    p.compile.required.Sat p.variance ρ ↔ p.Valid ρ := by
  simp only [compile,publish,conjoin_exact,List.forall_mem_map,List.mem_eraseDups,Formula.hide_exact,
    Valid,ok,true_and]
  exact forall_congr' fun i => forall_congr' fun _ => exists_congr (read_exact ok i ρ)

theorem infer_exact (p : Program) (x) :
    p.infer = some x ↔ (∃ ρ, p.Valid ρ) ∧ x = p.compile := by
  unfold infer
  cases eq : p.closed with
  | false =>
    have bad : ¬ ∃ ρ, p.Valid ρ := by
      rintro ⟨ρ,h⟩
      rw [(closed_exact _).mpr h.1] at eq; contradiction
    simp [bad]
  | true =>
    have ok := (closed_exact _).mp eq
    have cond : (Center.solve p.compile.variance p.compile.required.clauses).isSome = true ↔
        ∃ ρ, p.Valid ρ := by
      rw [Option.isSome_iff_exists,Center.solve_exact]
      constructor
      · rintro ⟨σ,sat⟩
        exact ⟨_,(required_exact ok _).mp ⟨σ ∘ LetPoly.inner,by rw [LetPoly.unpack]; exact sat⟩⟩
      · rintro ⟨ρ,v⟩
        obtain ⟨τ,s⟩ := (required_exact ok ρ).mpr v
        exact ⟨_,s⟩
    simp only [↓reduceIte,Exports.validate,← cond]
    split <;> rename_i h <;> simp [h,eq_comm]

theorem rejection (p : Program) : p.infer = none ↔ ¬ ∃ ρ, p.Valid ρ := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  simp only [infer_exact,exists_and_left,exists_eq,and_true]

theorem instance_exact (run : p.infer = some x) (i ρ t) :
    Offers (x.get i) x.variance ρ t ↔ p.Instance i ρ t := by
  obtain ⟨⟨_,v⟩,rfl⟩ := (infer_exact _ _).mp run
  exact read_exact v.1 i ρ t

theorem query_exact (run : p.infer = some x) (qs ρ) :
    (x.query qs).Sat x.variance ρ ↔ p.Meets qs ρ := by
  obtain ⟨⟨_,v⟩,rfl⟩ := (infer_exact _ _).mp run
  simp only [Exports.query,Formula.both_exact,conjoin_exact,List.forall_mem_map,demand_exact,
    instance_exact run,Meets]
  exact and_congr_left' (required_exact v.1 ρ)

theorem principal (p : Program) (qs ρ) :
    (∃ x, p.infer = some x ∧ (x.query qs).Sat x.variance ρ) ↔ p.Meets qs ρ := by
  constructor
  · rintro ⟨x,h,s⟩; exact (query_exact h _ _).mp s
  · intro h
    have run := (infer_exact p _).mpr ⟨⟨_,h.1⟩,rfl⟩
    exact ⟨_,run,(query_exact run _ _).mpr h⟩

theorem solve_sound (h : p.solve qs = some ρ) : p.Meets qs ρ := by
  obtain ⟨x,run,s⟩ := Option.bind_eq_some_iff.mp h
  exact (query_exact run _ _).mp (Exports.sound s)

theorem solve_exact (p : Program) (qs) :
    (∃ ρ, p.solve qs = some ρ) ↔ ∃ ρ, p.Meets qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨x,run,s⟩ := (principal _ _ _).mpr h
    rw [solve,run,Option.bind_some]
    exact (Exports.solve_exact _ _).mpr ⟨_,s⟩

end Program
end Fresh.Interval.Scc
