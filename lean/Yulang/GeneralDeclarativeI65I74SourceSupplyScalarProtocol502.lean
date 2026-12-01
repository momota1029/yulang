import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarFixture502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414 (openHead spanTailCode494)
open OpenTail414.SpecX4 (fullStrProblem494 strRow494 original realStrModel494 real_str_point_model_fits494)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Knows)
open GeneralDeclarations (Declaration)
open CandidateTape485
open G06Scope498

theorem the_actual_scalar_fixture_has_only_its_one_original_candidate502
    {i ord : Nat} {d : Declaration}
    (atSource : OriginalRosterCell485 fullStrProblem494 i (ord,d)) :
    i = 0 ∧ ord = 0 ∧ d = original := by
  have visibleRows : visible485 fullStrProblem494 = [original] := rfl
  cases i with
  | succ i =>
    have atIndex := atSource.1
    simp [visibleRows] at atIndex
  | zero =>
    have got := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
    have real := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr strRoster502
    have pair := Option.some.inj (got.symm.trans real)
    exact ⟨rfl,congrArg Prod.fst pair,congrArg Prod.snd pair⟩

theorem this_nonempty_original_source_ledger_has_the_whole_model_part502
    (released : Bool) : SourceModelSound502 (strLedger502 released) := by
  constructor
  · intro m fit i ord d location _positive
    have aligns := (the_actual_scalar_fixture_has_only_its_one_original_candidate502 location).2.2
    rw [aligns]
    exact original_string_field_rules_out_the_int_candidate_in_every_old_model502 m fit.1
  · intro key _positive d location m fit capture head
    have aligns := (the_actual_scalar_fixture_has_only_its_one_original_candidate502 location).2.2
    rw [aligns] at head
    exact (the_real_positive_conflict_has_both_required_model_ranges502).1 m fit capture head

theorem the_actual_int_pattern_is_not_a_rigid_match_even_with_pending_output502 :
    ¬ HasRigidMatch502 fullStrProblem494 original := by
  rintro ⟨capture,head⟩
  exact (the_real_positive_conflict_has_both_required_model_ranges502).1
    realStrModel494 real_str_point_model_fits494 capture head

private theorem pendingHasNoClash502 (key : G06ConflictKey498) :
    ¬ KnownClash502 (strLedger502 false) key := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,backed,_,_,_⟩
  exact Bool.noConfusion ((strBacked502 false _).mp backed).1

private theorem pendingOriginalLowerUnknown502 :
    HasSourceUnknown502 (strLedger502 false) original := by
  refine ⟨0,⟨0,0,0⟩,openHead 20 9 8,spanTailCode494 20 8,rfl,rfl,declaredIntCode502,rfl,?_⟩
  rintro tag ⟨row,backed,_,_⟩
  exact Bool.noConfusion ((strBacked502 false row).mp backed).1

def scalarStageVerdict502 (released : Bool) : G05LocalVerdict487 :=
  if released then .rigidMismatch else .unresolved

theorem all_original_G05_source_meanings_in_this_scalar_stage_are_exactly_one_verdict502
    (released : Bool) (i ord : Nat) (d : Declaration) (v : G05LocalVerdict487) :
    LocalVerdict502 (strLedger502 released) i ord d v ↔
      i = 0 ∧ ord = 0 ∧ d = original ∧ v = scalarStageVerdict502 released := by
  have clash : HasCandidateClash502 (strLedger502 true) 0 0 :=
    ⟨strKey502,rfl,rfl,real_released_scalar_field_is_a_positive_independent_source_clash502⟩
  constructor
  · intro sound
    obtain ⟨rfl,rfl,rfl⟩ := the_actual_scalar_fixture_has_only_its_one_original_candidate502 sound.1
    refine ⟨rfl,rfl,rfl,?_⟩
    cases v with
    | rigidMatch => exact False.elim (the_actual_int_pattern_is_not_a_rigid_match_even_with_pending_output502 sound.2)
    | rigidMismatch =>
      cases released
      · obtain ⟨key,_,_,known⟩ := sound.2
        exact False.elim (pendingHasNoClash502 key known)
      · rfl
    | unresolved =>
      cases released
      · rfl
      · exact False.elim (sound.2.2.2 clash)
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨strRoster502,?_⟩
    cases released
    · exact ⟨pendingOriginalLowerUnknown502,
        the_actual_int_pattern_is_not_a_rigid_match_even_with_pending_output502,
        fun ⟨key,_,_,known⟩ => pendingHasNoClash502 key known⟩
    · exact clash

def actualCandidateWire502 (released : Bool) : List CandidateReceipt502 :=
  [⟨0,0,original,[0,77],scalarStageVerdict502 released⟩]

theorem scalar_stage_has_real_exact_G05_decoder_in_both_completion_states502 (released : Bool) :
    G05ExactLocalProtocol487 (readCandidateReceipt502 (actualCandidateWire502 released))
      (LocalVerdict502 (strLedger502 released)) := by
  constructor
  · intro i ord d token v read
    have condition : 0 = i ∧ 0 = ord ∧ original = d ∧ [0,77] = token ∨
        ¬ (0 = i ∧ 0 = ord ∧ original = d ∧ [0,77] = token) := Classical.em _
    rcases condition with ⟨rfl,rfl,rfl,rfl⟩ | invalid
    · have vIs : v = scalarStageVerdict502 released := by
        simpa [actualCandidateWire502,readCandidateReceipt502,eq_comm] using read
      exact (all_original_G05_source_meanings_in_this_scalar_stage_are_exactly_one_verdict502 ..).mpr
        ⟨rfl,rfl,rfl,vIs⟩
    · simp [actualCandidateWire502,readCandidateReceipt502,invalid] at read
  · intro i ord d v actual
    obtain ⟨rfl,rfl,rfl,rfl⟩ :=
      (all_original_G05_source_meanings_in_this_scalar_stage_are_exactly_one_verdict502 ..).mp actual
    exact ⟨[0,77],by simp [actualCandidateWire502,readCandidateReceipt502]⟩

theorem same_candidate_token_decodes_unresolved_then_definitive_mismatch502 :
    readCandidateReceipt502 (actualCandidateWire502 false) 0 0 original [0,77] = some .unresolved ∧
    readCandidateReceipt502 (actualCandidateWire502 true) 0 0 original [0,77] = some .rigidMismatch ∧
    readCandidateReceipt502 (actualCandidateWire502 true) 0 0 original [0,76] = none ∧
    readCandidateReceipt502 (actualCandidateWire502 true) 0 1 original [0,77] = none := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
