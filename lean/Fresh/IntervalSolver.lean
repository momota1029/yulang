import Fresh.IntervalModel

/-!
The same check serves two clients. solve supplies one witness, while
infer retains the full set of solutions as normalized inequalities.
-/
namespace Fresh.Interval
open Refine Small

def check (cs : Constraints) (ρ : Assignment) :=
  cs.all fun (a,b) => accepts (a.read ρ).ty (b.read ρ).test

def solve (cs : Constraints) : Option Assignment :=
  let ρ := (graph cs).candidate
  if check cs ρ then some ρ else none

def infer (cs : Constraints) : Option Constraints :=
  let g := graph cs
  if check cs g.candidate then some (decompose g.edges)
  else none

theorem check_exact (cs ρ) : check cs ρ = true ↔ Satisfies cs ρ := by
  rw [check,List.all_eq_true]
  constructor
  · exact fun h a b m => (input_exact _ _).mp (h (a,b) m)
  · rintro sat ⟨a,b⟩ m
    exact (input_exact _ _).mpr (sat a b m)

theorem solve_sound {cs ρ} (ok : solve cs = some ρ) : Satisfies cs ρ := by
  dsimp only [solve] at ok
  split at ok
  · rename_i yes
    cases ok
    exact (check_exact _ _).mp yes
  · contradiction

theorem solve_complete {cs ρ} (ok : Satisfies cs ρ) :
    solve cs = some (graph cs).candidate :=
  ite_eq_left ((check_exact _ _).mpr (model ok))

theorem solve_exact (cs) :
    (∃ ρ, solve cs = some ρ) ↔ ∃ ρ, Satisfies cs ρ := by
  constructor
  · rintro ⟨ρ,s⟩; exact ⟨ρ,solve_sound s⟩
  · rintro ⟨ρ,h⟩; exact ⟨_,solve_complete h⟩

theorem rejection (cs) : solve cs = none ↔ ¬ ∃ ρ, Satisfies cs ρ := by
  rw [← solve_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

theorem infer_exact (cs out) :
    infer cs = some out ↔ (∃ ρ, Satisfies cs ρ) ∧ out = normalize cs := by
  rw [← solve_exact]
  change (if check cs (graph cs).candidate then some (normalize cs) else none) = _ ↔ _
  dsimp only [solve]
  split <;> simp [eq_comm]

theorem principal (cs ρ) :
    (∃ out, infer cs = some out ∧ Satisfies out ρ) ↔ Satisfies cs ρ := by
  constructor
  · rintro ⟨out,ok,sat⟩
    obtain ⟨_,rfl⟩ := (infer_exact _ _).mp ok
    exact (normalize_exact _ _).mp sat
  · intro sat
    exact ⟨_,(infer_exact _ _).mpr ⟨⟨ρ,sat⟩,rfl⟩,(normalize_exact _ _).mpr sat⟩

end Fresh.Interval
