import Yulang.GeneralDeclarativeI65I74OriginalNamedAvailability507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table attach)

def availabilityReportAtKey507 (key : G06SiteKey498) (ready : Bool) : G06Report498 :=
  if ready then .ready key else .delayed key

/-- Only the old named availability lane. It cannot make a raw K2, mismatch or
flat certificate, and never lets this lane run in preference to raw K2. -/
def findOldAvailabilityWitness507 (p : FullProblem) (t : Table)
    (f : G06ReadFrame498 p) (key : G06SiteKey498) (ready : Bool) (original : List Nat) :
    Option G06FiniteWitness498 :=
  if checkG06ActualRawRoot498 p then none
  else if (attach p.old.state.core.current.ordinary t).isSome then
    findOriginalNamedWitness507 p t f key ready original
  else none

theorem old_envelope_named_lane_expands_with_unchanged_priority507
    (p : FullProblem) (t : Table) (f : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (key : G06SiteKey498) (ready : Bool) (w : G06FiniteWitness498) :
    checkG06ConcreteEnvelope499 p t f conflict (.inr (availabilityReportAtKey507 key ready)) (.inr w) =
      if checkG06ActualRawRoot498 p then false
      else if (attach p.old.state.core.current.ordinary t).isSome then
        checkG06NamedAvailability498 p t f checkG06ExactCorrelationNat499 key ready w
      else false := by
  cases ready <;> cases root : checkG06ActualRawRoot498 p <;>
    simp [availabilityReportAtKey507,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
      checkG06LocalWire498,root]
  all_goals decide

theorem named_availability_witness_search_is_exact_for_the_unchanged_envelope507
    (p : FullProblem) (t : Table) (f : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (key : G06SiteKey498) (ready : Bool) (src : List Nat) :
    (findOldAvailabilityWitness507 p t f key ready src).isSome = true ↔
      ∃ data, checkG06ConcreteEnvelope499 p t f conflict
        (.inr (availabilityReportAtKey507 key ready)) (.inr ⟨src,data⟩) = true := by
  rw [show (∃ data, checkG06ConcreteEnvelope499 p t f conflict
      (.inr (availabilityReportAtKey507 key ready)) (.inr ⟨src,data⟩) = true) ↔
    ∃ data : List Nat, (if checkG06ActualRawRoot498 p then false
      else if (attach p.old.state.core.current.ordinary t).isSome then
        checkG06NamedAvailability498 p t f checkG06ExactCorrelationNat499 key ready ⟨src,data⟩
      else false) = true by
    simp only [old_envelope_named_lane_expands_with_unchanged_priority507]]
  cases hr : checkG06ActualRawRoot498 p <;>
    cases ha : (attach p.old.state.core.current.ordinary t).isSome
  · simp [findOldAvailabilityWitness507,hr,ha]
  · simpa [findOldAvailabilityWitness507,hr,ha] using
      generated_named_witness_exactly_replaces_supplied_local_data507 p t f key ready src
  · simp [findOldAvailabilityWitness507,hr]
  · simp [findOldAvailabilityWitness507,hr]

theorem returned_availability_witness_works_for_every_conflict_callback507
    (p : FullProblem) (t : Table) (f : G06ReadFrame498 p)
    (key : G06SiteKey498) (ready : Bool) (src : List Nat) {w : G06FiniteWitness498}
    (h : findOldAvailabilityWitness507 p t f key ready src = some w)
    (conflict : G06ReadConflict498) :
    w.original = src ∧ checkG06ConcreteEnvelope499 p t f conflict
      (.inr (availabilityReportAtKey507 key ready)) (.inr w) = true := by
  unfold findOldAvailabilityWitness507 at h
  split at h
  · contradiction
  · rename_i root
    split at h
    · rename_i attachOk
      obtain ⟨same,ok⟩ := generated_named_witness_retains_receipt_and_passes_old_check507 p t f key ready src h
      exact ⟨same,by simp [old_envelope_named_lane_expands_with_unchanged_priority507,root,attachOk,ok]⟩
    · contradiction

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
