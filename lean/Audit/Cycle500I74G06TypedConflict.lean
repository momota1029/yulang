import Yulang.GeneralDeclarativeI65I74G06FixedGoal500
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

set_option maxHeartbeats 13000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.TypedConflict500
open OpenTail414 (checked_local_field_mismatch_excludes_exactly_the_reported_candidate_head496)
open OpenTail414.SpecX4 (fullStrProblem494 strRow494 strSpan494 actualConflictClaim494
  strOutputReportTable496 strOutputReportAttached496 original realStrModel494 real_str_point_model_fits494)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeWitnessOrigins350 (visible Table)
open GeneralDeclarativeHead320 (Equation)

private def key500 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),1,strRow494 1,.base .int,.base .str⟩

private def done500 (flag : Bool) (owner : Nat) : Prop := flag = true ∧ owner = 77
private def table500 (flag : Bool) : Table := strOutputReportTable496 (if flag then [77] else [])

private def support500 (flag : Bool) : Supported fullStrProblem494.old.state.core.current.ordinary (done500 flag) where
  derivesFrom row origin := match origin with
    | .source => False
    | .output owner => row = strRow494 1 ∧ owner = 77
  ordinary := by
    intro row origin justified
    cases origin with
    | source => exact False.elim justified
    | output owner =>
      obtain ⟨rfl,rfl⟩ := justified
      exact (strOutputReportAttached496 (if flag then [77] else [])).produced _ List.mem_cons_self

private theorem row_support500 (flag : Bool) (row : Equation) :
    row ∈ (restriction (support500 flag)).equations ↔ flag = true ∧ row = strRow494 1 := by
  rw [backed_iff]
  constructor
  · rintro ⟨origin,real,use⟩
    cases origin with
    | source => exact False.elim real
    | output who =>
      cases use with
      | completed h => exact ⟨h.1,real.1⟩
  · rintro ⟨h,rfl⟩
    exact ⟨.output 77,⟨rfl,rfl⟩,.completed ⟨h,rfl⟩⟩

private theorem exactSupport500 (flag : Bool) : G06SupportExact498 (support500 flag) (table500 flag) := by
  refine ⟨⟨strOutputReportAttached496 (if flag then [77] else [])⟩,?_,?_⟩
  · intro k known
    change k ∈ [(strRow494 1,77)] at known
    obtain rfl := List.mem_singleton.mp known
    cases flag <;> simp [table500,strOutputReportTable496,done500]
  · intro row
    rw [row_support500]
    cases flag with
    | false =>
      change row ∈ ([] : List Equation) ↔ false = true ∧ row = strRow494 1
      simp
    | true =>
      change row ∈ [strRow494 1] ↔ true = true ∧ row = strRow494 1
      simp

private def readConflict500 (flag : Bool) (key : G06ConflictKey498) (token : List Nat) : Bool :=
  flag && (decide (key = key500) && decide (token = [0,77,1]))
private def known500 (flag : Bool) (key : G06ConflictKey498) : Prop :=
  flag = true ∧ key = key500

private theorem original_typed_input_is_exact_for_the_actual_backed_str_conflict500 (flag : Bool) :
    G06ConflictInputExact498 (support500 flag) (readConflict500 flag) (known500 flag) := by
  constructor
  · intro key
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨[0,77,1],by simp [readConflict500,h]⟩
    · rintro ⟨t,yes⟩
      simp only [readConflict500,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact ⟨yes.1,yes.2.1⟩
  · intro key allowed
    obtain ⟨rfl,rfl⟩ := allowed
    have checked : OpenTail414.checkOriginalWhereReport496 fullStrProblem494 strSpan494 actualConflictClaim494
        (strOutputReportTable496 [77]) (.fieldMismatch 0) = true := by decide +kernel
    obtain ⟨_,d,cell,no⟩ := checked_local_field_mismatch_excludes_exactly_the_reported_candidate_head496
      (strOutputReportAttached496 [77]) checked
    have expected : OriginalRosterCell485 fullStrProblem494 0 (0,original) :=
      (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
    have same : d = original := by
      exact Option.some.inj (cell.1.symm.trans expected.1)
    subst d
    refine ⟨original,.record 20 (.app 9 []) (.var 8),⟨0,0,0⟩,expected,?_,?_,rfl,?_,?_,rfl,?_,no⟩
    · decide +kernel
    · rfl
    · exact (row_support500 true _).mpr ⟨rfl,rfl⟩
    · exact alias_refl _
    · decide +kernel

private def frame500 : G06ReadFrame498 fullStrProblem494 := fun _ => none
private def noFrame500 : G06FrameAuthority498 fullStrProblem494 := fun _ => False

private def conf500 (flag : Bool) (key : G06ConflictKey498) (tokens : List Nat) : Bool :=
  checkG06ConcreteEnvelope499 fullStrProblem494 (table500 flag) frame500
    (readConflict500 flag) (.inr (.positiveMismatch key)) (.inr ⟨[],tokens⟩)

theorem actual_stored_str_conflict_requires_completion_and_the_exact_original_receipt500 :
    conf500 false key500 [0,77,1] = false ∧
    conf500 true key500 [0,77,1] = true ∧
    conf500 true {key500 with found := .base .int} [0,77,1] = false ∧
    conf500 true {key500 with originalSite := 2} [0,77,1] = false ∧
    conf500 true key500 [0,77,2] = false := by decide +kernel

theorem accepted_actual_str_conflict_excludes_the_original_head_in_a_real_model500 :
    Fits fullStrProblem494.old.state realStrModel494 ∧
    G06OriginalModelEvidence498 realStrModel494 noFrame500 (.positiveMismatch key500) := by
  have fit : Fits fullStrProblem494.old.state realStrModel494 := real_str_point_model_fits494
  have exactFrame : G06FrameInputExact498 frame500 noFrame500 := by
    intro a
    simp [frame500,noFrame500]
  exact ⟨fit,(concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (exactSupport500 true) exactFrame (original_typed_input_is_exact_for_the_actual_backed_str_conflict500 true)
    (.positiveMismatch key500) ⟨[],[0,77,1]⟩
    actual_stored_str_conflict_requires_completion_and_the_exact_original_receipt500.2.1).2 _ fit⟩

#print axioms original_typed_input_is_exact_for_the_actual_backed_str_conflict500
#print axioms actual_stored_str_conflict_requires_completion_and_the_exact_original_receipt500
#print axioms accepted_actual_str_conflict_excludes_the_original_head_in_a_real_model500

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.TypedConflict500
