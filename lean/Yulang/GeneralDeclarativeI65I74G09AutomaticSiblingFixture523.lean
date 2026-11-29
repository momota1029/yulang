import Yulang.GeneralDeclarativeI65I74G09SiblingAutomaticEntry523
import Yulang.GeneralDeclarativeI65I74G09SiblingFixtureModels523

set_option maxHeartbeats 55000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517

def g09PhysicalSiblingTable523 (rows : List (RetainedEquation g09SiblingState523)) :
    List (PhysicalEvent509 (g09SiblingAt523 rows)) :=
  [⟨g09SiblingOwner523,g09SiblingOwnerEvent523,g09SiblingOwnerSelected523 _ rfl⟩,
   ⟨g09SiblingWriter523,g09SiblingWriterEvent523,g09SiblingWriterSelected523 _ rfl⟩]

theorem actual_sibling_wire_is_discovered_at_the_source_depth_and_not_supplied_by_the_report523 :
    g09PhysicalDepth523 (g09PhysicalSiblingTable523 []) = 2 ∧
    (match produceG09SiblingPassFromPhysicalTable523 (g09PhysicalSiblingTable523 [])
      g09SiblingOwner523 0 0 with
     | some (.cons (.node 1 .nil) .nil) => true
     | _ => false) = true := by
  decide +kernel

theorem an_unavailable_actual_sibling_or_an_audit_duplicate_produces_no_automatic_wire523 :
    (produceG09SiblingPassFromPhysicalTable523 ((g09PhysicalSiblingTable523 []).take 1)
      g09SiblingOwner523 0 0).isSome = false ∧
    (produceG09SiblingPassFromPhysicalTable523 (g09PhysicalSiblingTable523 [] ++ (g09PhysicalSiblingTable523 []).drop 1)
      g09SiblingOwner523 0 0).isSome = false := by
  decide +kernel

def runAutomaticallyBuiltG09Sibling523 (applied atEnd reversed : Bool) : Option Bool := do
  let retained := if applied then g09AfterRealSibling523.state.retained else []
  let p := g09SiblingAt523 retained
  let table := if reversed then (g09PhysicalSiblingTable523 retained).reverse else g09PhysicalSiblingTable523 retained
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  pure (checkG09WithPhysicalSiblingTable523 table g09SiblingOwner523 (if reversed then 1 else 0)
    0 atEnd (g09SiblingReadCandidates523 retained)
    g09SiblingChecked523 g09ScalarPositions522 g09Rel522 coords g09Permit522
    receipt [57,58,59] X6Ambiguous417.report417)

theorem target_finalization_with_no_supplied_sibling_wire_works_in_both_physical_table_orders523 :
    runAutomaticallyBuiltG09Sibling523 false true false = some false ∧
    runAutomaticallyBuiltG09Sibling523 true false false = some false ∧
    runAutomaticallyBuiltG09Sibling523 true true false = some true ∧
    runAutomaticallyBuiltG09Sibling523 true true true = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
