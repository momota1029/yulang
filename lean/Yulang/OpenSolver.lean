import Yulang.OpenReview
import Yulang.OpenMemo
import Yulang.ValueBoundSolvers

/-!
# Least assignments for open signed constraints with fixed rows

Even outside the decidable fragment the returned lower bound is necessary.
A residual answer states that this bound fails an outstanding comparison,
not that every larger assignment fails.
-/

namespace Yulang
namespace OpenGraph

open SignedStructural ValueBoundSolvers

inductive Answer (m d : Nat) (K : Type) where
  | solved (v : Fin m → Ty d K)
  | unsat
  | residual (lower : Fin m → Ty d K)

variable {m d : Nat} {K : Type}
local notation "R" => Fin m → Directed.Row d K
local notation "V" => Fin m → Ty d K

def Below (P : (V) → Prop) (v : V) := ∀ w, P w → ∀ i, Subtype (v i) (w i)

def Answer.Valid (P : (V) → Prop) (complete : Bool) : Answer m d K → Prop
  | .solved v => P v ∧ Below P v
  | .unsat => ¬ ∃ v, P v
  | .residual v => ¬ P v ∧ Below P v ∧ complete ≠ true

variable [DecidableEq K]

def Plan.solve (r : R) (s : Plan m) (_flat : ∀ j ∈ s.bounds, j.flat = true) :
    Answer m d K :=
  if s.rows.all (Rows.check r) then
    match solveSigned (edges r s.bounds) with
    | none => .unsat
    | some z =>
      let v := cache (restrict z) s.guards
      match review r v s.guards with
      | .accept => .solved v
      | .refute => .unsat
      | .pending => .residual v
  else .unsat

private theorem rows_iff (r : R) (s : Plan m) (v : V) :
    s.rows.all (Rows.check r) = true ↔ ∀ q ∈ s.rows, q.holds (assign r v) := by
  simp only [List.all_eq_true, Rows.check_exact r v]
  rfl

theorem Plan.solve_valid (r : R) (s : Plan m) (flat : ∀ j ∈ s.bounds, j.flat = true) :
    (s.solve r flat).Valid (fun v => s.holds (assign r v)) (s.guards.all Job.passive) := by
  unfold solve
  split
  · rename_i rows
    cases hit : solveSigned (edges r s.bounds) with
    | none =>
      rintro ⟨w, sat⟩
      obtain ⟨z, ok, _⟩ := (edges_exact r _ flat w).mpr sat.2.1
      exact (solveSigned_none_iff _).mp hit ⟨z, ok⟩
    | some z =>
      obtain ⟨least, sat⟩ := (solveSigned_some_iff _ _).mp hit
      have low : Below (fun v => s.holds (assign r v)) (restrict z) := by
        intro w hw i
        obtain ⟨u, hu, rfl⟩ := (edges_exact r _ flat w).mpr hw.2.1
        rw [least]
        exact ValueBounds.least_below hu.lower (Fin.castAdd s.bounds.length i)
      have verdict := review_valid r (restrict z) s.guards
      simp only [cache_eq]
      cases e : review r (restrict z) s.guards <;> rw [e] at verdict
      · have bounds := (edges_exact r _ flat _).mp ⟨z, sat, rfl⟩
        exact ⟨⟨(rows_iff r s _).mp rows, bounds, verdict⟩, low⟩
      · exact fun ⟨w, hw⟩ => verdict w (low w hw) hw.2.2
      · exact ⟨fun hw => verdict.1 hw.2.2, low, verdict.2⟩
  · rename_i miss
    exact fun ⟨w, hw⟩ => miss ((rows_iff r s w).mpr hw.1)

end OpenGraph

namespace TypeConstraintGraph
open OpenGraph SignedStructural
variable {m d : Nat} {K : Type} [DecidableEq K]
local notation "R" => Fin m → Directed.Row d K
local notation "V" => Fin m → Ty d K

def solveOpen (r : R) (p : Problem m) : Answer m d K :=
  (pack p).solve r (pack_flat p)

def completeFragment (p : Problem m) : Bool :=
  (pack p).guards.all Job.passive

theorem solveOpen_valid (r : R) (p : Problem m) :
    (solveOpen r p).Valid (fun v => Holds (model d K) r v p) (completeFragment p) := by
  have eq : (fun v : V => Holds (model d K) r v p) =
      (fun v => (pack p).holds (assign r v)) := by
    rw [pack_eq]
    funext v
    exact propext ((Tree.plan_exact _ _).trans (OpenGraph.compile_exact r v p)).symm
  rw [eq]
  exact Plan.solve_valid r _ (pack_flat p)

theorem solveOpen_least (r : R) (p : Problem m) (v : V) (hit : solveOpen r p = .solved v) :
    Holds (model d K) r v p ∧
      ∀ w : V, Holds (model d K) r w p → ∀ i, Subtype (v i) (w i) := by
  have ok := solveOpen_valid r p
  rw [hit] at ok
  exact ok

theorem solveOpen_rejects (r : R) (p : Problem m) (hit : solveOpen r p = .unsat) :
    ¬ ∃ v, Holds (model d K) r v p := by
  have ok := solveOpen_valid r p
  rw [hit] at ok
  exact ok

theorem solveOpen_complete (r : R) (p : Problem m) (within : completeFragment p = true) :
    (∃ v, solveOpen r p = .solved v) ↔ ∃ v, Holds (model d K) r v p := by
  constructor
  · rintro ⟨v, hit⟩
    exact ⟨v, (solveOpen_least r p v hit).1⟩
  · intro sat
    have ok := solveOpen_valid r p
    cases hit : solveOpen r p <;> rw [hit] at ok
    · exact ⟨_, rfl⟩
    · exact False.elim (ok sat)
    · exact False.elim (ok.2.2 within)

theorem solveOpen_unsat_iff (r : R) (p : Problem m) (within : completeFragment p = true) :
    solveOpen r p = .unsat ↔ ¬ ∃ v, Holds (model d K) r v p := by
  refine ⟨solveOpen_rejects r p, fun absent => ?_⟩
  have ok := solveOpen_valid r p
  cases hit : solveOpen r p <;> rw [hit] at ok
  · exact False.elim (absent ⟨_, ok.1⟩)
  · exact False.elim (ok.2.2 within)

end TypeConstraintGraph
end Yulang
