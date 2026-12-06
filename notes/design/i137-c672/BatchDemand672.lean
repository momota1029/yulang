import Demand672

namespace Dots.I137.C672
open Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def requestsNative : Request → Bool
  | .done _ => false
  | .needNative => true

def needsBatch (requests : List Request) : Bool :=
  requests.any requestsNative

def score (requests : List Request) (value : Option Bool) : List (Option Bool) :=
  requests.map fun r => applyVerdict r value

def executeBatch (requests : List Request) (native : IO (Option Bool)) : IO (List (Option Bool)) :=
  if needsBatch requests then (do let value ← native; pure (score requests value))
  else pure (score requests none)

theorem any_iff_contains_native (requests : List Request) :
    needsBatch requests = true ↔ .needNative ∈ requests := by
  simp [needsBatch,List.any_eq_true]
  constructor
  · rintro ⟨r,mem,needed⟩
    cases r with
    | done b => simp [requestsNative] at needed
    | needNative => exact mem
  · intro h
    exact ⟨.needNative,h,rfl⟩

theorem no_batch_request_means_every_filling_is_irrelevant
    (requests : List Request) (no : needsBatch requests = false) (a b : Option Bool) :
    score requests a = score requests b := by
  have absence : Request.needNative ∉ requests := by
    intro h
    have e := (any_iff_contains_native requests).mpr h
    rw [no] at e
    contradiction
  simp only [score]
  apply List.map_congr_left
  intro x mem
  cases x with
  | done val => rfl
  | needNative => exact False.elim (absence mem)

theorem different_verdicts_change_a_batch_with_a_native_request (requests : List Request)
    (needed : Request.needNative ∈ requests) (a b : Option Bool) (diff : a ≠ b) :
    score requests a ≠ score requests b := by
  intro eq
  have eq' := List.map_inj_left.mp eq (.needNative) needed
  exact diff eq'

theorem batch_answer_changes_exactly_at_a_demand (requests : List Request) :
    score requests (some false) ≠ score requests (some true) ↔ needsBatch requests = true := by
  constructor
  · intro h
    cases n : needsBatch requests with
    | true => rfl
    | false => exact False.elim (h (no_batch_request_means_every_filling_is_irrelevant _ n _ _))
  · intro h
    exact different_verdicts_change_a_batch_with_a_native_request _ ((any_iff_contains_native _).mp h) _ _ (by decide)

theorem a_batch_with_demand_has_no_verdict_independent_answer
    (requests : List Request) (needed : needsBatch requests = true) :
    ¬ ∃ answer, ∀ b : Bool, score requests (some b) = answer := by
  rintro ⟨result, compute⟩
  exact ((batch_answer_changes_exactly_at_a_demand requests).mpr needed)
    ((compute false).trans (compute true).symm)

def fromOriginal (files : List OriginalFile) (q : OriginalOccurrence)
    (candidates : List Pilot650) : List Request :=
  candidates.map (request files q)

theorem replay_from_a_single_native_verdict_matches_archived_checks
    (files : List OriginalFile) (q : OriginalOccurrence) (xs : List Pilot650) (v : Bool) :
    score (fromOriginal files q xs) (some v) =
      xs.map (fun x => some (checkWithDiagnosticGuard (fun _ _ => v) files q x)) := by
  simp only [fromOriginal,score,List.map_map]
  exact List.map_congr_left (fun x _ => known_native_answer_agrees_with_the_exact_archived_checker files q x v)

theorem no_demand_makes_the_batch_effect_free (requests : List Request)
    (no : needsBatch requests = false) (native : IO (Option Bool)) :
    executeBatch requests native = pure (score requests none) := by
  simp [executeBatch,no]

theorem at_demand_the_batch_is_one_read (requests : List Request)
    (yes : needsBatch requests = true) (native : IO (Option Bool)) :
    executeBatch requests native = (do let value ← native; pure (score requests value)) := by
  simp [executeBatch,yes]

#print axioms any_iff_contains_native
#print axioms no_batch_request_means_every_filling_is_irrelevant
#print axioms different_verdicts_change_a_batch_with_a_native_request
#print axioms batch_answer_changes_exactly_at_a_demand
#print axioms a_batch_with_demand_has_no_verdict_independent_answer
#print axioms replay_from_a_single_native_verdict_matches_archived_checks
#print axioms no_demand_makes_the_batch_effect_free
#print axioms at_demand_the_batch_is_one_read
end Dots.I137.C672
