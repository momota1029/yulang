import Yulang.GeneralDeclarativeI65I74G11CompoundHeadFixture525
import Yulang.GeneralDeclarativeI65I74G11EmitFromOriginalFrames525

set_option maxHeartbeats 66000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open CandidateTape485
open OriginalElection524
open ResidualScope508 (PhysicalOriginalFrame509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree eqTree eqResult)
open WhereAssociated432 (compareWrites432)

def runOriginalCompound525 (known : Bool) (gate : Option PreElection485)
    (children : List (PhysicalOriginalFrame509 compoundNoAtlasProblem525)) : Option Checker408.Result :=
  emitExplicitFromOriginalFrames525 (compoundHeadReader525 known) gate children

def observedCompoundResult525 (r : Checker408.Result) : Bool :=
  eqTree r.tree (dictionaryTree frozenMixedDictionary521) &&
  eqResult r.verdict (.selected frozenMixedDictionary521) &&
  compareWrites432 expectedCompoundWrites525 r.writes

theorem computed_g11_report_keeps_original_winner_and_where_child_with_empty_old_root_atlas525 :
    electOriginalSeat524 (compoundHeadReader525 true) (some (.allSafe [1])) = some ⟨0,1,91⟩ ∧
    (readLiteralG08Body518 (s := compoundNoAtlasState525) compoundFrame525 compound_decl_is_identified525).isSome = false ∧
    (runOriginalCompound525 true (some (.allSafe [1])) [originalCompoundChild525]).map
      observedCompoundResult525 = some true := by
  decide +kernel

theorem no_output_source_can_replace_a_missing_head_gate_or_original_child525 :
    (runOriginalCompound525 false (some (.allSafe [1])) [originalCompoundChild525]).isSome = false ∧
    (runOriginalCompound525 true none [originalCompoundChild525]).isSome = false ∧
    (runOriginalCompound525 true (some (.allSafe [0])) [originalCompoundChild525]).isSome = false ∧
    (runOriginalCompound525 true (some (.recursive [1])) [originalCompoundChild525]).isSome = false ∧
    (runOriginalCompound525 true (some (.allSafe [1])) []).isSome = false ∧
    (runOriginalCompound525 true (some (.allSafe [1])) [originalCompoundChild525,originalCompoundChild525]).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
