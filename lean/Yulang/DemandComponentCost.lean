import Yulang.DemandComponentSolve
import Yulang.DemandComponentScale

/-!
# Counting the batch tests of unrestricted component solving

Count only calls to the batch solver. Indexing, labeling and the
work inside one call have different cost measures.
-/
namespace Yulang.Demand.Components

open Inference (Comp)
open SignedStructural

variable {n d : Nat} {K : Type} [DecidableEq K]
local notation "B" => Bound (Fin n) (Comp (model d K))

def measure (g : Flow (Fin n)) : List (Circuit B) → Bool × Nat
  | [] => (true, 0)
  | p :: ps =>
    let (ok, k) := p.solveCounted g
    if ok then
      let (answer, rest) := measure g ps
      (answer, k + rest)
    else (false, k)

theorem measure_spec (g : Flow (Fin n)) (ps : List (Circuit B)) :
    (measure g ps).1 = ps.all (Circuit.solve g) ∧
    (measure g ps).2 ≤ (ps.map Circuit.paths).sum := by
  induction ps with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons p ps ih =>
    have bound := Circuit.visits_le g p
    simp only [measure, Circuit.solveCounted_exact, List.all_cons, List.map_cons, List.sum_cons]
    cases p.solve g
    · exact ⟨rfl, Nat.le_trans bound (Nat.le_add_right ..)⟩
    · exact ⟨ih.1, Nat.add_le_add bound ih.2⟩

def survey {g : Flow (Fin n)} {route : Fin n → List (Fin n)}
    (_ : Conflicts.Routes g route) (p : Circuit B) :=
  measure g (parts route p)

theorem survey_spec {g : Flow (Fin n)} {route : Fin n → List (Fin n)}
    (r : Conflicts.Routes g route) (p : Circuit B) :
    (survey r p).1 = solve r p ∧
    (survey r p).2 ≤ ((parts route p).map Circuit.paths).sum := measure_spec _ _

end Yulang.Demand.Components

namespace Yulang.Demand.ComponentScale

open Components

theorem separated (k : Nat) :
    (survey single_routes (problem k)).1 = false ∧
    (survey single_routes (problem k)).2 ≤ 2 * (k+1) := by
  obtain ⟨eq, le⟩ := survey_spec single_routes (problem k)
  rw [component_paths] at le
  refine ⟨?_, le⟩
  rw [eq]
  exact Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true
    ((reject k).symm.trans ((Circuit.solve_iff ..).mpr ((solve_iff single_routes _).mp ok)))

end Yulang.Demand.ComponentScale
