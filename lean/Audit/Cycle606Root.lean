import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootComplete606
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples DemandGate Payload
open SurfaceA1Goal570 (itemType returned labelKey)

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

def actualEmptyRecursiveChild : File :=
  fileOf (emptyChild604.rows.dropLast.map SurfaceA1Goal570.Located.value ++ [.call recLabelCall])

theorem empty_recursive_source_is_authored_with_its_original_call :
    AuthoredFile actualEmptyRecursiveChild.text.toByteArray actualEmptyRecursiveChild ∧
      CallAt actualEmptyRecursiveChild 12 recLabelCall := by
  have syntaxOk : SyntaxScope actualEmptyRecursiveChild :=
    (syntaxScope_fileOf_iff_grammar _).mpr (by decide)
  exact ⟨authored_scope_has_exact_range syntaxOk,rfl⟩

def HasExactRootDecision (f : File) (q : Nat) (c : Call) : Prop :=
  ∃ p seats reached result,
    rosterOriginal f.text.toByteArray q = some (p,seats) ∧ ExactOriginalRoster f.text.toByteArray f q c p seats ∧
    readOriginalDemandRoot f.text.toByteArray q = some reached ∧ checkRoot f.text.toByteArray q = some result ∧
    ExactRootDecision f.text.toByteArray f q c p seats reached result

theorem frozen_root_prop_applies_to_four_actual_original_calls
    (frozen : ScopedOriginalPreHeadRootCheck606) :
    HasExactRootDecision keepsRec 11 keepCall ∧
    HasExactRootDecision inspectsRec 11 recLabelCall ∧
    HasExactRootDecision bothLabel604 11 seedCall ∧
    HasExactRootDecision actualEmptyRecursiveChild 12 recLabelCall := by
  have prior := original_keep_and_label_supply_fixed_goal_premises
  have two := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples.dual_label_has_two_written_calls_in_scope
  exact ⟨frozen _ _ _ _ prior.1.1 prior.1.2,frozen _ _ _ _ prior.2.1 prior.2.2,
    frozen _ _ _ _ (authored_scope_has_exact_range two.1) two.2.1,
    frozen _ _ _ _ empty_recursive_source_is_authored_with_its_original_call.1
      empty_recursive_source_is_authored_with_its_original_call.2⟩

theorem proved_root_contract_applies_to_four_actual_original_calls :
    HasExactRootDecision keepsRec 11 keepCall ∧
    HasExactRootDecision inspectsRec 11 recLabelCall ∧
    HasExactRootDecision bothLabel604 11 seedCall ∧
    HasExactRootDecision actualEmptyRecursiveChild 12 recLabelCall :=
  frozen_root_prop_applies_to_four_actual_original_calls
    unchanged_scoped_original_prehead_root_check_holds

def rootControls : IO Unit := do
  let b := actualEmptyRecursiveChild.text.toByteArray
  let some (.noChildHead _) := runOriginal b 12
    | throw (IO.userError "fixture lacks the genuine older no-child case")
  if followOriginal b 12 != some none || checkRoot b 12 != some (some true) then
    throw (IO.userError "candidate-dependent skip was substituted for a reached-root result")
  if readField b 12 != some (some ⟨10,labelKey "next",2,itemType 12,0,returned 10⟩) then
    throw (IO.userError "the tested self arc was not derived from the expected physical field")
  if checkRoot keepsRec.text.toByteArray 11 != some none then
    throw (IO.userError "a captured recursion without a where demand was classified")
  if checkRoot bothLabel604.text.toByteArray 11 != some (some false) ||
     checkRoot bothLabel604.text.toByteArray 12 != some (some true) then
    throw (IO.userError "two real calls in one original file lost the distinction of actual roots")
  if checkRoot checkRose.text.toByteArray 11 != some (some false) ||
     checkRoot wrongAzure.text.toByteArray 11 != some (some false) then
    throw (IO.userError "an expected output influenced the root check")
  if (checkRoot bothLabel604.text.toByteArray 0).isSome || (checkRoot ⟨#[255]⟩ 11).isSome then
    throw (IO.userError "bad input reported a regular decision")
  IO.println "PASS real source-first Keep, named, recursive, empty-child, output controls and invalid input"

#eval rootControls

#print axioms actual_equal_port_values_supply_declared_ordinary_comparison
#print axioms ordinary_singleton_cover_decides_the_local_declared_strict_return
#print axioms ordinary_singleton_bit_decides_its_nonempty_self_arc
#print axioms exact_prehead_record_supplies_its_real_field_and_endpoint_values
#print axioms no_prehead_field_means_no_additional_structural_edge
#print axioms recovered_prehead_field_supplies_both_quotient_edge_directions
#print axioms a_ground_prehead_has_a_faithful_empty_ordinary_cover
#print axioms unchanged_scoped_original_prehead_root_check_holds
#print axioms original_computed_reached_root_has_its_declared_meaning
#print axioms empty_recursive_source_is_authored_with_its_original_call
#print axioms frozen_root_prop_applies_to_four_actual_original_calls
#print axioms proved_root_contract_applies_to_four_actual_original_calls

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Examples
