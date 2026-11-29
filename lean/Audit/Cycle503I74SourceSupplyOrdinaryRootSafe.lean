import Yulang.GeneralDeclarativeI65I74SourceSupplyOrdinaryRootSafe503

set_option maxHeartbeats 8000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OrdinaryRootFixture503
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeOrigins321 (Supported from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table)
open CommonNominalFullCarrier (subtype_refl)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open NativeCenter503 (physicalString503 point503 fixedModes503)
open G06Scope498
open Checker408 (Problem)

private def pattern503 : Pattern := .record 11 (.var 0) (.var 1)
private def original503 : Declaration := ⟨81,7,[pattern503],[],[],[]⟩
private def bundle503 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,1,[]⟩]⟩,[original503]⟩

private def build503 : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile bundle503
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,[physicalString503]⟩,[]⟩,[],[],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61],⟨7,[point503],[]⟩⟩⟩

private def problem503 : FullProblem := liftProblem (build503.get (by decide +kernel))
private def model503 : I72.Model := ⟨fun _ => (.base .str,Common.rowEmpty),fun _ => none,fun _ => none⟩
private theorem attached_actual_old_model503 : Fits problem503.old.state model503 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro pair present
    change pair ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    change row ∈ [physicalString503] at present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row present
    change row ∈ [] at present
    cases present
  · intro read present
    change read ∈ [] at present
    cases present

private def rooted503 : Supported problem503.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
  | .source => row = physicalString503
  | .output _ => False
  ordinary := by
    intro row origin proof
    cases origin with
    | source => subst row; exact List.mem_cons_self
    | output _ => exact False.elim proof

private def ledger503 : SourceLedger502 problem503 where
  done := fun _ => False
  backed := rooted503
  table := ⟨[physicalString503],[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ mem => mem,fun _ impossible => False.elim (List.not_mem_nil impossible)⟩⟩
  released := by intro _ impossible; cases impossible
  visible := by
    intro row
    change row ∈ [physicalString503] ↔ _
    rw [GeneralDeclarativeOrigins321.backed_iff]
    constructor
    · intro mem
      exact ⟨.source,List.mem_singleton.mp mem,.source⟩
    · rintro ⟨src,seen,available⟩
      cases available with
      | source => exact List.mem_singleton.mpr seen
      | completed notDone => exact False.elim notDone

private def key503 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),0,physicalString503,.records,.base .str⟩
private theorem originalCell503 : OriginalRosterCell485 problem503 0 (0,original503) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
private theorem known503 : KnownClash502 ledger503 key503 := by
  refine ⟨original503,pattern503,point503,.record 11 (.variable 0) (.variable 1),
    .record 11 (.variable 0) (.variable 1),[],originalCell503,rfl,rfl,rfl,rfl,
    .here,rfl,.here,?_,alias_refl _,rfl,by decide⟩
  exact from_source rooted503 rfl
private theorem rootSite503 : OrdinaryRootSite503 problem503 key503 original503 := by
  refine ⟨pattern503,point503,.record 11 (.variable 0) (.variable 1),rfl,rfl,rfl,?_,rfl,rfl,.here⟩
  intro name args notRecord
  change Pattern.record 11 (.var 0) (.var 1) = .app name args at notRecord
  cases notRecord

theorem an_actual_ordinary_record_candidate_has_the_safe_positive_root_clash503 :
    Fits problem503.old.state model503 ∧
    checkSourceSupplyClash503 ledger503 key503 ⟨[],[]⟩ = true ∧
    (∀ (m : I72.Model), Fits problem503.old.state m → ∀ capture,
      ¬ All₂ (DeepHead problem503.old.state.core capture)
        problem503.old.root.demand.arguments original503.head) := by
  refine ⟨attached_actual_old_model503,?_,?_⟩
  · apply (compiled_clash_input_keeps_the_original_raw_root_priority_and_exact_local_token503 ..).mpr
    refine ⟨?_,known503,rfl⟩
    rw [← g06_raw_root_test_does_not_need_a_support_table498]
    decide +kernel
  · exact an_independent_backed_root_clash_with_nonapplication_shape_rejects_in_all_old_fits503
      known503 ⟨original503,originalCell503,rootSite503⟩ original503 originalCell503

#print axioms a_zero_action_physical_probe_preserves_ordinary_assignment_in_each_old_fit503
#print axioms nonapplication_root_reads_supply_the_missing_ordinary_bridge503
#print axioms an_independent_backed_root_clash_with_nonapplication_shape_rejects_in_all_old_fits503
#print axioms an_actual_ordinary_record_candidate_has_the_safe_positive_root_clash503

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OrdinaryRootFixture503
