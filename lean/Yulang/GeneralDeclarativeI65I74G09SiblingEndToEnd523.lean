import Yulang.GeneralDeclarativeI65I74G09SiblingCandidateFixture523

set_option maxHeartbeats 55000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open WholeMerge517
open ResidualScope508

def g09ActualSiblingRows523 : Option (List (RetainedEquation g09SiblingState523)) :=
  readG09SiblingRows523 (g09SiblingCatalogue523 g09SiblingProblem523 rfl)
    g09SiblingOwner523 0 0 g09SiblingWire523

def g09ExactSiblingWrite523 : Check408.Write :=
  ⟨[810,1],1,0,⟨76,89⟩,.explicit g09SiblingBody523,.node 5 [9,0] []⟩

def g09SiblingRun523 (install atFileEnd : Bool) (ownerSlot focusIdx : Nat)
    (wire : ForestCode509) (omitGround : Bool := false) (claimed : List Nat := [57,58,59])
    (report : Check408.Result := X6Ambiguous417.report417) : Option (List (Nat × Bool) × Bool) := do
  let initialRows ← g09ActualSiblingRows523
  let retained := if install then (applyNovelG09Rows523 g09SiblingProblem523 initialRows).state.retained else []
  let p := g09SiblingAt523 retained
  let (coords,receipt) ← produceOpenSignedReceipt519 p g09SiblingChecked523
    g09ScalarPositions522 g09Rel522 g09Permit522
  let bits ← readOpenSignedRoster519 p g09SiblingChecked523 g09ScalarPositions522
    g09Rel522 coords g09Permit522 receipt
  pure (bits,checkG09AfterOriginalSiblingPass523 (g09SiblingCatalogue523 p rfl)
    g09SiblingOwner523 ownerSlot focusIdx wire atFileEnd
    (g09SiblingReadCandidates523 retained omitGround)
    g09SiblingChecked523 g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt claimed report)

theorem the_actual_sibling_read_has_one_literal_int_write_at_its_own_occurrence523 :
    g09ActualSiblingRows523.map (List.map decodeRowWrite509) = some [g09ExactSiblingWrite523] := by
  rfl

/-- The same three original candidates were visited in all runs. The
actual (not fabricated) sibling row delays final ambiguity until it
is in the exact same source ledger and the file boundary has closed. -/
theorem genuine_sibling_write_blocks_and_reread_at_file_end_allows_three_way_ambiguity523 :
    g09SiblingRun523 false true 0 0 g09SiblingWire523 = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true false 0 0 g09SiblingWire523 = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 0 0 g09SiblingWire523 = some ([(2,false),(3,false),(4,false)],true) := by
  decide +kernel

theorem actual_g09_stable_sibling_read_rejects_missing_positional_or_written_substitutions523 :
    g09SiblingRun523 true true 0 0 .nil = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 1 0 g09SiblingWire523 = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 0 1 g09SiblingWire523 = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 0 0 g09SiblingWire523 true = some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 0 0 g09SiblingWire523 false [57,58,58,59] =
      some ([(2,false),(3,false),(4,false)],false) ∧
    g09SiblingRun523 true true 0 0 g09SiblingWire523 false [57,58,59]
      {X6Ambiguous417.report417 with writes := [g09ExactSiblingWrite523]} =
      some ([(2,false),(3,false),(4,false)],false) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
