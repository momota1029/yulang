import Yulang.GeneralDeclarativeI65I74SurfaceRunnerActual588
import Yulang.GeneralDeclarativeI65I74SurfaceSourceJointActual590
import Yulang.GeneralDeclarativeI65I74SurfaceReverseCounterfactual590

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace ControlsProbe
open SurfaceA1Goal570.Positive Positive575 Third575 MethodRivals573 Runner588
open RecursivePrincipal582 RecursivePrincipal582.RootRouting584
open NominalWhere579.Snapshot581.EnumRoster586
open InputCoordinates475 (rawAt)

def controls := (
    (lowerAuthoredFile588 thirdFile 10).isSome,
    (routeWrittenSolvedRoot (Emit574.emittedTape thirdFile 10)).map (fun o =>
      match o.outcome with
      | .reachedK2 ps => ps.map (fun (b : SolvedWhere583.Probe) => b.receipt.parent.registryOrdinal)
      | _ => []),
    (makeRecursivePositiveWire thirdFile 10).isSome,
    (lowerAuthoredFile588 Boundary577.duplicateFile 11).isSome,
    (routeWrittenEnum587 (Emit574.emittedTape Boundary577.duplicateFile 11)).map (·.elected),
    (makeEnumPositiveWire588 Boundary577.duplicateFile 11).isSome,
    (lowerAuthoredFile588 fileWithTwoMethodRoles 11).isSome)
#eval controls
#guard controls == (true,some [2],false,true,some none,false,false)

#eval (decide (SyntaxScope NominalWhere579.twiceWhereFile),
  rootOffers NominalWhere579.twiceWhereFile "ShowPack" (.inl 0))
#guard decide (SyntaxScope NominalWhere579.twiceWhereFile)
#guard rootOffers NominalWhere579.twiceWhereFile "ShowPack" (.inl 0) ==
  [(2,.applicable (some 0)),(4,.applicable (some 0))]

-- The extra same-named method has no impl at all. C570 stops at the role-name scan.
#eval (methodRoles fileWithTwoMethodRoles MethodRivals573.actualCall,
  rootOffers fileWithTwoMethodRoles "ShowPack" (.inl 0),
  rootOffers fileWithTwoMethodRoles "Spare" (.inl 0))
#guard (rootOffers fileWithTwoMethodRoles "Spare" (.inl 0)).isEmpty
#guard rootOffers fileWithTwoMethodRoles "ShowPack" (.inl 0) == [(2,.applicable (some 0))]

example : ∀ r w, checkOriginalFile588 thirdFile 10 (.source r) (.source w) = false :=
  recursive_showPack_lowers_but_has_no_checked_positive_report.2
example : ∀ r w, checkOriginalFile588 Boundary577.duplicateFile 11 (.source r) (.source w) = false :=
  duplicate_child_lowers_but_does_not_gain_an_accepted_report.2

def physical (f : File) := do
  let packet ← lowerAuthoredFile588 f 10
  let (a,_) ← inferWrittenRecursiveScheme (Emit574.emittedTape f 10)
  return (a.retSlot,a.rhsSlot,a.itemSlot,a.nextLabel == labelKey "next",
    (rawAt packet.problem).normal.intervals)
#eval physical captureFile
#eval physical thirdFile
#guard physical captureFile == some (36,37,43,true,[(37,36),(36,43),(43,36)])
#guard physical captureFile == physical thirdFile

-- The established model separation must specialize to the actual source component.
example : RegularNestedModels.Models rowLe actualRecursiveComponent.graph originalEdges
    (anyReturnGraph actualRecursiveComponent.nextLabel) anyReturnVal ∧
    ¬ RegularNestedModels.Models rowLe actualRecursiveComponent.graph Joint590.counterfactualEdges
      (anyReturnGraph actualRecursiveComponent.nextLabel) anyReturnVal :=
  (Joint590.unchanged_bottom_satisfies_both_distinct_raw_model_families actualRecursiveComponent).2.2

#check Joint590.actual_36_37_43_are_not_identified_by_the_joint_type_equality
#print axioms frozen_surface_recursive_principal_goal_holds
#print axioms Joint590.actual_bottom_is_least_at_all_three_slots_together
#print axioms Joint590.unchanged_bottom_satisfies_both_distinct_raw_model_families

end ControlsProbe
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
