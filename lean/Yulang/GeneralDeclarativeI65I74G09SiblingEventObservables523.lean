import Yulang.GeneralDeclarativeI65I74G09SiblingReplayAfterAppend523

set_option maxHeartbeats 50000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open ExplicitPick419 (eqWrite eq_write419)

def eqG09WriteSequence523 : List Check408.Write → List Check408.Write → Bool
  | [],[] => true
  | a::as,b::bs => eqWrite a b && eqG09WriteSequence523 as bs
  | _,_ => false

theorem exact_sibling_write_sequence_keeps_every_literal_row_and_its_order523
    (a b : List Check408.Write) : eqG09WriteSequence523 a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqG09WriteSequence523]
  | cons a as ih =>
    cases b with
    | nil => simp [eqG09WriteSequence523]
    | cons b bs => simp [eqG09WriteSequence523,eq_write419,ih]

/-- Observation includes the actual authoritative declaration, the
exact ordered literal requests, and the complete physical write code.
Irrelevant function data in an event's proof is not observed. -/
def SameG09EventObservation523 {p : FullProblem} (a b : PhysicalEvent509 p) : Prop :=
  a.2.1.frame.decl.id = b.2.1.frame.decl.id ∧
    a.2.1.kids = b.2.1.kids ∧
    Check408.encodedEventWrites a.2.1 = Check408.encodedEventWrites b.2.1

def compareG09EventObservation523 {p : FullProblem} (a b : PhysicalEvent509 p) : Bool :=
  letI := requestEq509
  (a.2.1.frame.decl.id == b.2.1.frame.decl.id) && decide (a.2.1.kids = b.2.1.kids) &&
    eqG09WriteSequence523 (Check408.encodedEventWrites a.2.1) (Check408.encodedEventWrites b.2.1)

theorem finite_sibling_event_comparison_is_exact_for_the_original_observables523
    {p : FullProblem} (a b : PhysicalEvent509 p) :
    compareG09EventObservation523 a b = true ↔ SameG09EventObservation523 a b := by
  simp [compareG09EventObservation523,SameG09EventObservation523,
    exact_sibling_write_sequence_keeps_every_literal_row_and_its_order523,and_assoc]

def checkG09TableObservations523 {p : FullProblem} (table : List (PhysicalEvent509 p)) : Bool :=
  table.all fun a => table.all fun b =>
    if eqOriginalWhereDemand523 a.1 b.1 then compareG09EventObservation523 a b else true

theorem the_observational_g09_table_audit_is_exact_for_all_same_request_pairs523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) :
    checkG09TableObservations523 table = true ↔
      ∀ a ∈ table, ∀ b ∈ table, a.1 = b.1 → SameG09EventObservation523 a b := by
  simp only [checkG09TableObservations523,List.all_eq_true]
  constructor
  · intro h a ha b hb same
    have yes := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mpr same
    exact (finite_sibling_event_comparison_is_exact_for_the_original_observables523 ..).mp
      (by simpa only [yes,ite_true] using h a ha b hb)
  · intro h a ha b hb
    by_cases same : eqOriginalWhereDemand523 a.1 b.1 = true
    · simp only [same,ite_true]
      exact (finite_sibling_event_comparison_is_exact_for_the_original_observables523 ..).mpr
        (h a ha b hb ((original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mp same))
    · simp [same]

def CoherentG09SiblingObservations523 {p : FullProblem} (read : ReadActualEvents509 p) : Prop :=
  ∀ q i j (a b : ActualEventCell509 p q), read q i = some a → read q j = some b →
    SameG09EventObservation523 ⟨q,a⟩ ⟨q,b⟩

theorem a_checked_g09_observation_table_agrees_across_independently_read_proofs523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (ok : checkG09TableObservations523 table = true) :
    CoherentG09SiblingObservations523 (readOriginalEventTable509 table) := by
  intro q i j a b ha hb
  have aa := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp ha
  have bb := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp hb
  exact (the_observational_g09_table_audit_is_exact_for_all_same_request_pairs523 table).mp ok
    ⟨q,a⟩ (List.mem_of_getElem? aa) ⟨q,b⟩ (List.mem_of_getElem? bb) rfl

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
