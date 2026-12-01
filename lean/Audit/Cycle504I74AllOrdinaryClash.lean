import Yulang.GeneralDeclarativeI65I74OrdinarySourceClash504
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

set_option maxHeartbeats 22000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompoundFixture504
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeOrigins321 (Supported)
open CommonNominalFullCarrier (Ty nominal pair variant subtype_refl)
open RetainedFull445 (FullProblem liftProblem)
open NativeCenter503 (point503 fixedModes503)
open G06Scope498
open Checker408 (Problem)

private def pattern504 : Pattern := .variant 15 (.app 12 [.app 10 [.app 9 []],.app 11 []])
private def original504 : Declaration := ⟨82,7,[pattern504],[],[],[]⟩
private def sourceBundle504 : InputBundle :=
  let roster : List Row :=
    [⟨9,some ⟨[],9⟩,.invariant⟩,
     ⟨10,some ⟨[.type],10⟩,.invariant⟩,
     ⟨11,some ⟨[],11⟩,.invariant⟩,
     ⟨12,some ⟨[.type,.type],12⟩,.primitive .pair⟩]
  ⟨⟨.absent,roster⟩,⟨.absent,roster⟩,⟨0,[⟨7,1,[]⟩]⟩,[original504]⟩

private def rawVariant504 : Equation := ⟨0,.variant 15 (.variable 2)⟩
private def rawPair504 : Equation := ⟨2,.primitive .pair [.variable 3,.variable 4]⟩
private def rawNominal504 : Equation := ⟨3,.nominal 10 [.variable 1]⟩
private def terminalString504 : Equation := ⟨1,.primitive (.scalar .str) []⟩
private def rawRows504 : List Equation :=
  [rawVariant504,rawPair504,rawNominal504,terminalString504]

private def built504 : Option Problem := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile sourceBundle504
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,rawRows504⟩,[]⟩,[],[],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[62],⟨7,[point503],[]⟩⟩⟩

private def compoundProblem504 : FullProblem := liftProblem (built504.get (by decide +kernel))
private def actualNominal504 : Ty := nominal 10 [.inl (.base .str)]
private def actualPair504 : Ty := pair actualNominal504 (.base .str)
private def atSite504 : Nat → Ty
  | 0 => variant 15 actualPair504
  | 2 => actualPair504
  | 3 => actualNominal504
  | _ => .base .str
private def compoundModel504 : I72.Model := ⟨fun i => (atSite504 i,Common.rowEmpty),fun _ => none,fun _ => none⟩

theorem a_real_ordinary_compound_state_has_an_old_fit504 :
    Fits compoundProblem504.old.state compoundModel504 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro pair present
    change pair ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    change row ∈ rawRows504 at present
    simp only [rawRows504,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row present
    change row ∈ [] at present
    cases present
  · intro read present
    change read ∈ [] at present
    cases present

private theorem real_backed_terminal_row504 : terminalString504 ∈ compoundProblem504.old.state.core.current.ordinary.equations :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private def backedCompound504 : Supported compoundProblem504.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom row
  | .source => row = terminalString504
  | .output _ => False
  ordinary := by
    intro row origin backed
    cases origin with
    | source => subst row; exact real_backed_terminal_row504
    | output _ => exact False.elim backed

private def compoundLedger504 : SourceLedger502 compoundProblem504 where
  done := fun _ => False
  backed := backedCompound504
  table := ⟨[terminalString504],[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ mem => (List.mem_singleton.mp mem).symm ▸ real_backed_terminal_row504,
    fun _ impossible => False.elim (List.not_mem_nil impossible)⟩⟩
  released := by intro _ impossible; cases impossible
  visible := by
    intro row
    change row ∈ [terminalString504] ↔ _
    rw [GeneralDeclarativeOrigins321.backed_iff]
    constructor
    · intro mem
      exact ⟨.source,List.mem_singleton.mp mem,.source⟩
    · rintro ⟨origin,proof,available⟩
      cases available with
      | source => exact List.mem_singleton.mpr proof
      | completed notDone => exact False.elim notDone

private def compoundKey504 : G06ConflictKey498 :=
  ⟨0,0,0,(0,0,0),1,terminalString504,.nominal 9 0,.base .str⟩

theorem the_actual_variant_pair_nominal_path_succeeds_only_in_the_broader_ordinary_scope504 :
    checkCheckedRecordLocation504 compoundProblem504 compoundKey504 = false ∧
    readClashWithScope504 compoundLedger504 (checkOriginalOrdinaryOnly504 compoundProblem504)
      compoundKey504 [] = true ∧
    ordinaryOnlyG06Envelope504 compoundLedger504 (.inr (.positiveMismatch compoundKey504))
      (.inr ⟨[],[]⟩) = true ∧
    ordinaryOnlyG06Envelope504 compoundLedger504
      (.inr (.positiveMismatch {compoundKey504 with originalSite := 4})) (.inr ⟨[],[]⟩) = false ∧
    ordinaryOnlyG06Envelope504 compoundLedger504 (.inr (.positiveMismatch compoundKey504))
      (.inr ⟨[],[9]⟩) = false := by
  decide +kernel

theorem the_actual_compound_source_has_the_G06_and_G05_same_model_conclusions504 :
    G06OriginalModelEvidence498 compoundModel504 compoundLedger504.allowed (.positiveMismatch compoundKey504) ∧
    ∃ d, LocalModelEvidence502 compoundLedger504 compoundModel504 0 0 d .rigidMismatch := by
  constructor
  · exact all_checked_ordinary_only_envelope_lanes_keep_the_original_G06_model_meaning504
      compoundLedger504 _ _ the_actual_variant_pair_nominal_path_succeeds_only_in_the_broader_ordinary_scope504.2.2.1
      compoundModel504 a_real_ordinary_compound_state_has_an_old_fit504
  · exact all_original_ordinary_only_clash_receipts_supply_the_same_G05_mismatch504
      compoundLedger504 compoundKey504 []
      the_actual_variant_pair_nominal_path_succeeds_only_in_the_broader_ordinary_scope504.2.1
      compoundModel504 ((fits_iff_fitsFull_liftState ..).mp a_real_ordinary_compound_state_has_an_old_fit504)

#print axioms same_ordinary_rigid_step_preserves_model_equivalence504
#print axioms equivalent_start_values_stay_equivalent_along_every_paired_ordinary_path504
#print axioms same_original_written_and_physical_probes_carry_the_same_old_model_value504
#print axioms ordinary_only_source_selection_is_exact_on_the_original_head504
#print axioms an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504
#print axioms every_ordinary_only_typed_clash_refutes_the_same_roster_model_head504
#print axioms all_original_ordinary_only_clashes_supply_exact_G06_input504
#print axioms all_original_ordinary_only_clash_receipts_supply_the_same_G05_mismatch504
#print axioms all_checked_ordinary_only_envelope_lanes_keep_the_original_G06_model_meaning504
#print axioms a_real_ordinary_compound_state_has_an_old_fit504
#print axioms the_actual_variant_pair_nominal_path_succeeds_only_in_the_broader_ordinary_scope504
#print axioms the_actual_compound_source_has_the_G06_and_G05_same_model_conclusions504

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompoundFixture504
