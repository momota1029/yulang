import Yulang.GeneralDeclarativeI65I74ShapeScopedG05Mismatch504
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ShapeFixture504
open GeneralDeclarativeI65 (Origin B6OccurrenceAtlas401)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeOrigins321 (Supported from_source)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open CommonNominalFullCarrier (subtype_refl)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open NativeCenter503 (point503 fixedModes503 physicalString503)
open G06Scope498
open Checker408 (Problem)

private def pattern504 : Pattern := .app 10 [.app 9 []]
private def original504 : Declaration := ⟨83,7,[pattern504],[],[],[]⟩
private def bundle504 : InputBundle :=
  let ctor : List Row := [⟨9,some ⟨[],9⟩,.invariant⟩,⟨10,some ⟨[.type],10⟩,.invariant⟩]
  ⟨⟨.absent,ctor⟩,⟨.absent,ctor⟩,⟨0,[⟨7,1,[]⟩]⟩,[original504]⟩

private def modes504 : CommonDeclaredNominalInspection.Registry :=
  List.replicate 10 [] ++ [[⟨.value,.invariant⟩]]
private def native504 : Origin :=
  ⟨0,[62,0],.nominal 10 [.inl (.point (.ordinary (.var 0))) ]⟩
private def reflexive504 : PresenceNormalForm.Atom Nat := .tyLe (.var 0) (.var 0)
private def built504 : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile bundle504
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[reflexive504],[]⟩,[physicalString503]⟩,[]⟩,modes504,[native504],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[62],⟨7,[point503],[]⟩⟩⟩

private def problem504 : FullProblem := liftProblem (built504.get (by decide +kernel))
private def model504 : I72.Model := ⟨fun _ => (.base .str,Common.rowEmpty),fun _ => none,
  fun n => if n = 0 then some native504.endpoint else none⟩

theorem the_incompatible_shape_fixture_still_has_a_real_old_fit504 :
    Fits problem504.old.state model504 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ [reflexive504] at present
    obtain rfl := List.mem_singleton.mp present
    exact subtype_refl _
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
    change read ∈ [native504] at present
    obtain rfl := List.mem_singleton.mp present
    rfl

private def backed504 : Supported problem504.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
  | .source => row = physicalString503
  | .output _ => False
  ordinary := by
    intro row origin proof
    cases origin with
    | source => subst row; exact List.mem_cons_self
    | output _ => exact False.elim proof

private def ledger504 : SourceLedger502 problem504 where
  done := fun _ => False
  backed := backed504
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

private def key504 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),0,physicalString503,.nominal 10 1,.base .str⟩

private theorem known504 : KnownClash502 ledger504 key504 := by
  refine ⟨original504,pattern504,point503,.nominal 10 [.nominal 9 []],.nominal 10 [.nominal 9 []],[],
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    rfl,rfl,rfl,rfl,.here,rfl,.here,?_,alias_refl _,rfl,by decide⟩
  exact from_source backed504 rfl

private theorem actual_window504 :
    anyAuthorisedNativeWindow504 problem504.old.state.core point503 pattern504 = true := by
  let s := problem504.old.state.core
  have source : s.origins[0]? = some native504 := by rfl
  have ends : checkG06NativeEndpoints499 point503 s pattern504 native504 native504 = true := by decide +kernel
  have picked : readG06NativeSourcePair499 s point503 pattern504 0 0 =
      some (native504,native504) := by
    simp [readG06NativeSourcePair499,source,ends,Bind.bind,Option.bind]
  have license : GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment
      s.modes (10,1) = true := by decide +kernel
  have licensed : (GeneralDeclarativeWitnessSparseIntervals357.visited native504.endpoint ++
      GeneralDeclarativeWitnessSparseIntervals357.visited native504.endpoint).all
      (GeneralDeclarativeWitnessSparseIntervals357.hasLicense s.current.environment s.modes) = true := by
    simp [native504, GeneralDeclarativeWitnessSparseIntervals357.visited,
      GeneralDeclarativeWitnessSparseIntervals357.visitedList, license]
  have emitted : CommonRecursiveNominalIntervals.compileInContext s.modes false
      native504.endpoint native504.endpoint = some (List.replicate 4 reflexive504) := by decide +kernel
  have listed : reflexive504 ∈ s.current.ordinary.normal.ordinary := by
    change reflexive504 ∈ [reflexive504]
    exact List.mem_cons_self
  have window : checkG06ModeWindow499 s point503 pattern504 0 0 = true := by
    simp [checkG06ModeWindow499,picked,checkG06DeclaredComparison499,licensed,emitted,listed]
  obtain ⟨mode,_⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 _ _ _ _ _ window
  exact (native_window_search_is_exact504 ..).mpr ⟨mode⟩

private theorem wrong_shape504 :
    anyShapeCompatibleNativeWindow504 problem504.old.state.core point503 pattern504 = false := by
  cases out : anyShapeCompatibleNativeWindow504 problem504.old.state.core point503 pattern504 with
  | false => rfl
  | true =>
    obtain ⟨w,good⟩ := (compatible_window_scan_reflects_an_original_mode_window_with_shape504 ..).mp out
    have hL : w.lower = native504 := List.mem_singleton.mp w.lowerAuthored
    have hH : w.upper = native504 := List.mem_singleton.mp w.upperAuthored
    rw [hL,hH] at good
    have bad : nativeHeadShape504 problem504.old.state.core (normalize pattern504)
        native504.endpoint native504.endpoint = false := by decide +kernel
    rw [bad] at good
    contradiction

theorem a_real_window_with_an_incompatible_child_is_excluded_without_losing_the_clash504 :
    anyAuthorisedNativeWindow504 problem504.old.state.core point503 pattern504 = true ∧
    checkOriginalOrdinaryOnly504 problem504 key504 = false ∧
    readClashWithScope504 ledger504 (checkShapeExcludesNativeOnOriginal504 problem504) key504 [] = true := by
  have lookup : readOrdinaryRoot504 problem504 key504 = some (pattern504,point503,.nominal 10 [.nominal 9 []]) := rfl
  refine ⟨actual_window504,by simp [checkOriginalOrdinaryOnly504,lookup,actual_window504],?_⟩
  apply (an_exact_scope_guard_filters_only_the_original_typed_keys504 ledger504 _
    (the_shape_guard_is_exact_for_its_conservative_original_scope504 problem504) key504 []).mpr
  refine ⟨⟨known504,(the_shape_guard_is_exact_for_its_conservative_original_scope504 ..).mp ?_⟩,rfl⟩
  simp [checkShapeExcludesNativeOnOriginal504,lookup,wrong_shape504]

theorem the_shape_repair_has_both_original_model_witnesses_on_the_incompatible_window504 :
    G06OriginalModelEvidence498 model504 ledger504.allowed (.positiveMismatch key504) ∧
    ∃ d, LocalModelEvidence502 ledger504 model504 0 0 d .rigidMismatch := by
  have correct := a_real_window_with_an_incompatible_child_is_excluded_without_losing_the_clash504.2.2
  have root : checkG06ActualRawRoot498 problem504 = false := by decide +kernel
  have attached := (OpenTail414.attachment_membership_guard_is_exact496 ..).mpr ledger504.tableAttached
  have checked : shapeGuardedG06Envelope504 ledger504 (.inr (.positiveMismatch key504)) (.inr ⟨[],[]⟩) = true := by
    simp [shapeGuardedG06Envelope504,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
      attached,root,correct]
  exact ⟨shape_guarded_envelope_keeps_real_G06_meaning_in_every_old_fit504 ledger504 _ _ checked
    model504 the_incompatible_shape_fixture_still_has_a_real_old_fit504,
    shape_guarded_clash_gives_the_actual_G05_mismatch_in_any_full_fit504 ledger504 key504 [] correct
      model504 ((fits_iff_fitsFull_liftState ..).mp the_incompatible_shape_fixture_still_has_a_real_old_fit504)⟩

theorem the_genuine_c503_native_match_remains_outside_the_positive_shape_gate504 :
    readClashWithScope504 NativeCenter503.ledger503
      (checkShapeExcludesNativeOnOriginal504 NativeCenter503.realProblem503) NativeCenter503.clashKey503 [] = false := by
  cases h : readClashWithScope504 NativeCenter503.ledger503
      (checkShapeExcludesNativeOnOriginal504 NativeCenter503.realProblem503) NativeCenter503.clashKey503 [] with
  | false => rfl
  | true =>
    obtain ⟨d,roster,meaning⟩ := shape_guarded_clash_gives_the_actual_G05_mismatch_in_any_full_fit504
      NativeCenter503.ledger503 NativeCenter503.clashKey503 [] h NativeCenter503.actualFit503
      ((fits_iff_fitsFull_liftState ..).mp NativeCenter503.changed_center_does_not_prevent_a_real_old_model503)
    have origin : OriginalRosterCell485 NativeCenter503.realProblem503 0 (0,NativeCenter503.original503) :=
      (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
    have eq : d = NativeCenter503.original503 := congrArg Prod.snd
      (Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr origin)))
    subst d
    exact False.elim (meaning ⟨(fun _ => point503),GeneralDeclarativeI65.deep_heads_sound
      NativeCenter503.the_same_original_candidate_has_a_real_declared_native_head503 NativeCenter503.actualFit503
      NativeCenter503.changed_center_does_not_prevent_a_real_old_model503⟩)

theorem the_candidate_decoder_uses_the_same_original_positive_packet_not_other_verdicts504 :
    readShapeScopedMismatch504 ledger504 0 0 original504 [1] = some .rigidMismatch ∧
    readShapeScopedMismatch504 ledger504 0 0 original504 [0] = none ∧
    readShapeScopedMismatch504 ledger504 0 0 original504 [2] = none := by
  have roster : OriginalRosterCell485 problem504 0 (0,original504) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  have resolved : ShapeExcludesNativeOnOriginal504 problem504 key504 original504 :=
    ⟨pattern504,point503,.nominal 10 [.nominal 9 []],rfl,rfl,rfl,rfl,wrong_shape504⟩
  have answer : ShapeScopedCandidateMismatch504 ledger504 0 0 original504 :=
    ⟨roster,key504,rfl,rfl,known504,resolved⟩
  exact ⟨(the_partial_G05_positive_decoder_has_exact_scope_and_token504 ..).mpr ⟨rfl,rfl,answer⟩,rfl,rfl⟩

theorem actual_guarded_candidate_has_model_meaning_and_cannot_overlap_a_rigid_match504 :
    LocalModelEvidence502 ledger504 model504 0 0 original504 .rigidMismatch ∧
    ¬ LocalVerdict502 ledger504 0 0 original504 .rigidMatch := by
  have packet := the_candidate_decoder_uses_the_same_original_positive_packet_not_other_verdicts504.1
  have m := the_incompatible_shape_fixture_still_has_a_real_old_fit504
  exact ⟨an_accepted_positive_candidate_gives_model_evidence_for_the_actual_cell504 packet model504
      ((fits_iff_fitsFull_liftState ..).mp m),
    the_guarded_mismatch_cannot_overlap_with_the_same_roster_rigid_match_in_an_old_fit504 model504 m
      ((the_partial_G05_positive_decoder_has_exact_scope_and_token504 ..).mp packet).2.2⟩

#print axioms every_native_deep_read_passes_the_bounded_shape_test504
#print axioms a_negative_native_shape_is_independent_of_every_capture504
#print axioms compatible_window_scan_reflects_an_original_mode_window_with_shape504
#print axioms no_compatible_window_rules_out_all_actual_native_reads504
#print axioms a_state_without_a_native_window_cannot_have_a_shape_compatible_one504
#print axioms the_shape_guard_is_exact_for_its_conservative_original_scope504
#print axioms excluding_compatible_shape_need_not_exclude_all_native_windows504
#print axioms the_old_no_window_scope_is_contained_in_the_shape_guard504
#print axioms the_shape_guarded_clashes_supply_the_original_G06_input504
#print axioms shape_guarded_clash_gives_the_actual_G05_mismatch_in_any_full_fit504
#print axioms shape_guarded_envelope_keeps_real_G06_meaning_in_every_old_fit504
#print axioms the_incompatible_shape_fixture_still_has_a_real_old_fit504
#print axioms a_real_window_with_an_incompatible_child_is_excluded_without_losing_the_clash504

#print axioms the_shape_repair_has_both_original_model_witnesses_on_the_incompatible_window504
#print axioms the_genuine_c503_native_match_remains_outside_the_positive_shape_gate504

#print axioms positive_candidate_search_is_exact_for_the_same_original_roster504
#print axioms the_partial_G05_positive_decoder_has_exact_scope_and_token504
#print axioms the_partial_G05_positive_decoder_implements_the_existing_exact_protocol504
#print axioms the_same_scoped_candidate_mismatch_refutes_the_actual_old_model_head504
#print axioms the_guarded_mismatch_cannot_overlap_with_the_same_roster_rigid_match_in_an_old_fit504
#print axioms an_accepted_positive_candidate_gives_model_evidence_for_the_actual_cell504
#print axioms the_candidate_decoder_uses_the_same_original_positive_packet_not_other_verdicts504
#print axioms actual_guarded_candidate_has_model_meaning_and_cannot_overlap_a_rigid_match504

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ShapeFixture504
