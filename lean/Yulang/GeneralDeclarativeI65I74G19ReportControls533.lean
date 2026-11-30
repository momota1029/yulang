import Yulang.GeneralDeclarativeI65I74G19TernaryRoster533
import Yulang.GeneralDeclarativeI65I74G19ClassCoherence533

set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedAmbiguity522
open GeneralDeclarativeI65.I72.CandidateTape485 (PreElection485)
open GeneralDeclarativeI65.I72.OpenTail414 (checkRawDemandCycle496)

def oneCheck (r : ClassReport533) : Bool :=
  checkMergedClass533 (actualClass false) singleRoster .stableFileEnd (some (.allSafe [1])) true r

def twoCheck (r : ClassReport533) : Bool :=
  checkMergedClass533 (actualClass true) twoRoster .stableFileEnd (some (.allSafe [1,2])) true r

def copiedMember : ClassReport533 :=
  {singleReport with members := singleReport.members.set 2 (1,wireOfRequest533 rightRequest)}
def missingEmptyMember : ClassReport533 :=
  {singleReport with members := singleReport.members.take 2}
def wrongRepresentative : ClassReport533 :=
  {singleReport with representative := 1}
def movedRow : ClassReport533 :=
  {singleReport with obligations :=
    [⟨[500,0],0,0,6,51⟩,⟨[500,7],7,0,6,52⟩]}
def renamedRow : ClassReport533 :=
  {singleReport with obligations :=
    [⟨[500,0],0,0,6,51⟩,⟨[500,1],1,0,7,52⟩]}
def droppedRow : ClassReport533 :=
  {singleReport with obligations := singleReport.obligations.take 1}
def shuffled : ClassReport533 :=
  {singleReport with members := singleReport.members.reverse}

theorem actual_merged_report_cannot_drop_reorder_reidentify_or_copy_an_original_source_child533 :
    oneCheck copiedMember = false ∧ oneCheck missingEmptyMember = false ∧
      oneCheck wrongRepresentative = false ∧ oneCheck shuffled = false := by
  decide +kernel

theorem same_logical_target_cannot_move_rename_or_remove_an_original_output533 :
    oneCheck movedRow = false ∧ oneCheck renamedRow = false ∧ oneCheck droppedRow = false := by
  decide +kernel

theorem real_two_candidate_report_rejects_a_conflict_answer_even_with_all_original_rows533 :
    twoCheck {twoReport with result := .mergedChildConflict} = false ∧
    twoCheck {twoReport with result := .ambiguous [42]} = false := by
  decide +kernel

theorem original_conflicting_pair_does_not_replace_the_signed_gate_or_stable_epoch533 :
    (exactClassReport533 (actualClass false) singleRoster .stableFileEnd none true).result = .delegate ∧
    (exactClassReport533 (actualClass false) singleRoster .stableFileEnd (some (.allSafe [])) true).result = .delegate ∧
    (exactClassReport533 (actualClass false) singleRoster .stableFileEnd (some (.recursive [1])) true).result = .delegate ∧
    (exactClassReport533 (actualClass true) twoRoster .provisional (some (.allSafe [1,2])) true).result = .delegate := by
  decide +kernel

def cycleRaw : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[⟨11,.nominal 20 [.variable 11]⟩,leftFact,rightFact]⟩

theorem genuine_raw_cycle_remains_first_even_before_real_two_head_ambiguity_and_conflict533 :
    checkRawDemandCycle496 cycleRaw leftRequest.demand = true ∧
    originalDecision533 (checkRawDemandCycle496 cycleRaw leftRequest.demand) .stableFileEnd
      (some (.allSafe [1,2])) twoRoster.rawOrdinals twoRoster.matchIds twoRoster.waiting true = .rawRootK2 := by
  decide +kernel

end Yulang.MergedChild533.TernaryLiteral
