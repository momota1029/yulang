import Yulang.GeneralDeclarativeI65I74G08OpenPointCompatibility519

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open LiteralVisits473 (Checkpoint GuardedObservationInput)
open TypedRootSafety482 (requestRootCheckSound requestRootCheck)

theorem the_new_open_producer_lifts_every_valid_nonempty_old_point_receipt_without_changing_any_sign519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ ord key, allow ord key = true ↔ Allowed ord key)
    (nonempty : coords ≠ []) (point : OriginalDemandIsPoint519 p)
    (old : G05SignedReceipt489 n) (plans : List (ComputedOriginalCandidate486 n)) (bits : List (Nat × Bool))
    (valid : recheckG05FixedTape491 p gd pos rel coords allow old = some (plans,bits)) :
    ∃ new, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,new) ∧
      readOpenSignedRoster519 p gd pos rel coords allow new = some bits ∧
      gateOpenRoster519 p gd pos rel coords allow new = gateG05FixedReceipt491 p gd pos rel coords allow old := by
  obtain ⟨same,checked,compiler,_⟩ :=
    fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp valid
  have roots := requestRootCheckSound p pos rel old.roots checked
  have guards : ∀ i ∈ coords, GuardedObservationInput p.old.state.core pos rel i := by
    rw [← same]
    have oldGuards := (all_checked_request_roots_carry_guards_and_exact_list_length487 checked).2
    intro i member
    exact oldGuards i member
  have built : compileOpenRoster519 p gd pos rel
      (computedOriginalPalette486 p.old.state.core pos rel) coords allow = some plans := by
    rw [complete_open_roster_compiler_keeps_every_old_candidate_key_and_wire_on_point_demands519
      p gd pos rel _ coords allow point]
    cases coords with
    | nil => exact False.elim (nonempty rfl)
    | cons root tail => exact compiler
  have rootSafe := same ▸ roots
  obtain ⟨newRoots,made,exact⟩ := given_exact_old_guarded_safe_roots_the_computer_returns_all_in_same_order487
    rootSafe guards
  have newRootsNotEmpty : newRoots ≠ [] := by
    intro e
    apply nonempty
    simpa [e] using exact.symm
  let new : G05SignedReceipt489 n := ⟨newRoots,plans.map fun e => (e.authoredOrdinal,e.packet)⟩
  have produced : produceOpenSignedReceipt519 p gd pos rel allow = some (coords,new) := by
    simp [produceOpenSignedReceipt519,made,exact,built,newRootsNotEmpty,new,Option.bind]
  obtain ⟨fresh,read⟩ := any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519
    p gd pos rel allow produced
  obtain ⟨flags,gates⟩ := successful_open_and_original_signed_point_rosters_have_identical_bits_and_priority519
    p gd pos rel coords allow Allowed law point new old fresh bits read ⟨plans,valid⟩
  exact ⟨new,produced,flags ▸ read,gates⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
