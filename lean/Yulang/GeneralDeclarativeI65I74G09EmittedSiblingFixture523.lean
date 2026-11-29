import Yulang.GeneralDeclarativeI65I74G09SiblingAmbiguityProducer523
import Yulang.GeneralDeclarativeI65I74G09AutomaticSiblingFixture523

set_option maxHeartbeats 56000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open ResidualScope508
open WholeMerge517

def emitActualSiblingFixture523 (applied atEnd : Bool) (omitGround : Bool := false) :
    Option (List Nat × Checker408.Result) := do
  let retained := if applied then g09AfterRealSibling523.state.retained else []
  let p := g09SiblingAt523 retained
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  emitG09AmbiguityFromPhysicalSiblings523 (g09PhysicalSiblingTable523 retained) g09SiblingOwner523 0 0
    atEnd (g09SiblingReadCandidates523 retained omitGround) g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt

/-- This execution supplied neither the ambiguity report nor its IDs.
The result is the original three implementations, and the result
writes neither the selected sibling's int nor the focal str request. -/
theorem the_writing_sibling_fixture_emits_the_original_ids_and_no_writes_automatically523 :
    (emitActualSiblingFixture523 true true).map
      (fun r => (r.1,Check408.matchesNoWrites r.2 .ambiguous .ambiguous)) = some ([57,58,59],true) := by
  decide +kernel

theorem no_automatic_g09_output_is_created_while_the_scope_is_changing_or_a_real_cell_is_missing523 :
    (emitActualSiblingFixture523 false true).isSome = false ∧
    (emitActualSiblingFixture523 true false).isSome = false ∧
    (emitActualSiblingFixture523 true true true).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
