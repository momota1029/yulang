import Yulang.GeneralDeclarativeI65I74G11CompoundAdversarial525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (Ty record variant nominal subtype_refl)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 appending_original_target_rows_keeps_all_old_constraints509
  actualWriteEquation509 exact_physical_write_denotes_the_original_typed_row509)

def compoundActualOutputTy525 : Ty :=
  variant 111 (record 55 (nominal 20 [.inl (.base .bool)]) fixtureWholeTy517)

def compoundAssignments525 (t80 t81 t82 : Ty) : Assignment :=
  fun n => if n = 82 then (t82,Common.rowEmpty) else frozenMixedAssignment521 t80 t81 n

def compoundModel525 (t80 t81 t82 : Ty) : I72.Model :=
  let a := compoundAssignments525 t80 t81 t82
  ⟨a,modelViews compoundCore525.current a,mergeFixtureModel517.nativeSyntax⟩

theorem every_choice_at_the_three_exact_targets_is_a_genuine_prefit_for_the_same_source525
    (t80 t81 t82 : Ty) : FitsFull (compoundProblem525 true).state (compoundModel525 t80 t81 t82) := by
  apply (fits_iff_fitsFull_liftState (compoundState525 true) _).mp
  refine ⟨models_extend (by decide +kernel) _ ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    change row ∈ [(22,20),(20,23),(61,70),(70,62),(63,70),(70,64)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact subtype_refl _
  · intro row mem
    change row ∈ normalizedPlainRows521 at mem
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact eqv_refl _
  · intro row mem
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

def actualCompoundRows525 : List (RetainedEquation (compoundState525 true)) :=
  (produceExplicitRows525 (p := compoundProblem525 true) compoundFrame525 compound_decl_is_identified525).get
    (by decide +kernel)

theorem the_actual_compound_rows_decode_to_the_exact_independent_three_address_report525 :
    actualCompoundRows525.map decodeRowWrite509 = expectedCompoundWrites525 := by
  apply (WhereAssociated432.compare_writes_exact432 ..).mp
  decide +kernel

theorem evaluated_compound_rows_do_not_consult_any_of_their_output_target_assignments525
    (t80 t81 t82 : Ty) :
    expectedCompoundWrites525.map (actualWriteEquation509 (compoundModel525 t80 t81 t82)) =
      [some (80,fixtureWholeTy517),some (81,compoundActualOutputTy525),some (82,compoundActualOutputTy525)] := by
  rfl

def actualCompoundPost525 := appendExactRows509 (compoundProblem525 true) actualCompoundRows525

theorem one_model_fits_all_three_typed_compound_writes_after_they_are_actually_applied525 :
    FitsFull actualCompoundPost525.state (compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 compoundActualOutputTy525) := by
  let m := compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 compoundActualOutputTy525
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨every_choice_at_the_three_exact_targets_is_a_genuine_prefit_for_the_same_source525 _ _ _,?_⟩
  intro row member
  have w : decodeRowWrite509 row ∈ expectedCompoundWrites525 := by
    rw [←the_actual_compound_rows_decode_to_the_exact_independent_three_address_report525]
    exact List.mem_map_of_mem member
  change decodeRowWrite509 row ∈ [_ , _, _] at w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  have exactAt (w : Check408.Write) (value : Ty) (same : decodeRowWrite509 row = w)
      (actual : actualWriteEquation509 m w = some (w.target.target,value))
      (stored : (m.assignment w.target.target).1 = value) : row.Means m := by
    have atTarget := congrArg (fun w : Check408.Write => w.target.target) same
    change row.target = w.target.target at atTarget
    refine ⟨value,?_,?_⟩
    · rw [←exact_physical_write_denotes_the_original_typed_row509 m row,same,atTarget]
      exact actual
    · rw [atTarget,stored]
      exact eqv_refl _
  rcases w with first|second|last
  · exact exactAt _ fixtureWholeTy517 first rfl rfl
  · exact exactAt _ compoundActualOutputTy525 second rfl rfl
  · exact exactAt _ compoundActualOutputTy525 last rfl rfl

def wrongThirdType525 : Ty :=
  variant 112 (record 55 (nominal 20 [.inl (.base .bool)]) fixtureWholeTy517)

theorem the_last_repeated_name_still_constrains_its_own_distinct_target_after_writes525 :
    FitsFull (compoundProblem525 true).state
      (compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 wrongThirdType525) ∧
    ¬ FitsFull actualCompoundPost525.state
      (compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 wrongThirdType525) := by
  refine ⟨every_choice_at_the_three_exact_targets_is_a_genuine_prefit_for_the_same_source525 _ _ _,?_⟩
  intro fit
  let m := compoundModel525 fixtureWholeTy517 compoundActualOutputTy525 wrongThirdType525
  let final : Check408.Write := ⟨[710],1,2,⟨77,82⟩,compoundSecondBody525,realCompoundWire525⟩
  have listed : final ∈ actualCompoundRows525.map decodeRowWrite509 := by
    rw [the_actual_compound_rows_decode_to_the_exact_independent_three_address_report525]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨row,member,same⟩ := List.mem_map.mp listed
  have target : row.target = 82 := congrArg (fun w : Check408.Write => w.target.target) same
  obtain ⟨actual,read,equiv⟩ := ((appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit).2 row member
  have expected : row.output.receipt.actualEquation m = some (row.target,compoundActualOutputTy525) := by
    rw [←exact_physical_write_denotes_the_original_typed_row509 m row,same,target]
    rfl
  have equal := congrArg Prod.snd (Option.some.inj (read.symm.trans expected))
  change actual = compoundActualOutputTy525 at equal
  subst actual
  change CommonNominalFullCarrier.Equivalent (m.assignment row.target).1 compoundActualOutputTy525 at equiv
  rw [target] at equiv
  have no : (CommonNominalFullDemand.Head.variant 112) = .variant 111 :=
    GeneralDictionaryInspectionHeads215.tag_subtype
      (show GeneralDictionaryInspectionHeads215.Tagged wrongThirdType525 (.variant 112) from by intro e; rfl)
      (show GeneralDictionaryInspectionHeads215.Tagged compoundActualOutputTy525 (.variant 111) from by intro e; rfl)
      equiv.1
  cases no

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
