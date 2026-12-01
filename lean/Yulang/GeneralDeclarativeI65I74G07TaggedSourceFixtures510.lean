import Yulang.GeneralDeclarativeI65I74G07TaggedSourceCatalogue510
import Yulang.GeneralDeclarativeI65I74G07ActualJoinFixture510
import Yulang.GeneralDeclarativeI65I74G07DerivedProposalFixture510

set_option maxHeartbeats 30000000
set_option maxRecDepth 45000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeI65 (B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open RetainedFull445 (FullProblem liftProblem)

namespace AuthoredJoinFixture510

def originalB6JoinBody510 : Body := .explicit ⟨91,0,.var 31⟩
def originalPlanB6Join510 : B6MixedRhs401 actualJoinCore510 false
    (normalize (bodyPattern originalB6JoinBody510)) := .binder 31 ()

def actualJoinAtlas510 : B6OccurrenceAtlas401 actualJoinCore510 :=
  ⟨fun request ord i body =>
    letI := requestEq509
    if request = actualJoinRequest510 ∧ ord = 0 ∧ i.val = 0 then
      if named : body = originalB6JoinBody510 then some (named.symm ▸ originalPlanB6Join510)
      else none
    else none⟩

def typedActualJoinProblem510 : FullProblem :=
  liftProblem ⟨⟨actualJoinCore510,actualJoinAtlas510⟩,actualJoinRequest510⟩

def actualTaggedJoinSource510 : OriginalFrameSource510 typedActualJoinProblem510 actualJoinRequest510 :=
  .joined actualOriginalJoin510 rfl actualJoinCheckedRegistry510

def actualJoinCatalogue510 : List (TaggedPhysicalSource510 typedActualJoinProblem510) :=
  [⟨actualJoinRequest510,actualTaggedJoinSource510⟩]

theorem a_real_written_join_with_its_exact_typed_B6_body_passes_the_shared_planner510 :
    (planVisitTree510 (locateUniqueTaggedEvent510 actualJoinCatalogue510) 1 actualJoinRequest510).map packVisitTree509 =
    some (packVisitTree509 (.node 0 .nil)) := by decide +kernel

theorem the_joined_atlas_produces_its_literal_original_write_target510 :
    (readOriginalTaggedEvent510 actualJoinCatalogue510 actualJoinRequest510 0).map
      (fun e => (Check408.encodedEventWrites e.1).map
        (fun w => (w.occurrence,w.declarationOrdinal,w.outputOrdinal,w.target.target))) =
    some [([191,3],0,0,60)] := by decide +kernel

theorem even_a_real_join_row_does_not_resolve_a_duplicate_exact_request510 :
    (locateUniqueTaggedEvent510 (actualJoinCatalogue510 ++ actualJoinCatalogue510) actualJoinRequest510).isSome =
    false := by decide +kernel

end AuthoredJoinFixture510

namespace Counterexample509

def taggedOrderedCatalogue510 : List (TaggedPhysicalSource510 problem509) :=
  exactPinnedSources510.map fun a => ⟨a.1,.ordered a.2⟩

theorem the_original_ordered_tree_uses_the_same_old_visits_in_the_tagged_catalogue510 :
    (planVisitTree510 (locateUniqueTaggedEvent510 taggedOrderedCatalogue510) 2 root509).map packVisitTree509 =
    some (packVisitTree509 orderedVisit509) := by decide +kernel

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
