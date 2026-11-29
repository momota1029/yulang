import Yulang.GeneralDeclarativeI65I74G08FiniteNominal521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521
import Yulang.GeneralDeclarativeI65I74G08ActualApprovedNominalBody520

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessDeclaredState357 (Joined point)
open GeneralDeclarations (Declaration)
open CandidateTape485
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def reportOfOriginalApprovedJoin521 {p : FullProblem} {d : Declaration}
    (vis raw : Nat) (j : Joined p.old.state.core.current p.old.root.demand d) :
    G08NominalReport521 :=
  ⟨vis,raw,0,p.old.root.occurrence,j.tag,j.name,[(j.firstBinder,j.actualValue),(j.lastBinder,j.actualValue)]⟩

/-- Old approved point-shaped source judgments are instances of the
new declared view contract. The exact roster location is independent;
a singleton old evaluator is not needed to construct the local proof. -/
def originalApprovedJoinIsInFixedScope521 {p : FullProblem} {d : Declaration}
    (vis raw : Nat) (j : Joined p.old.state.core.current p.old.root.demand d)
    (cell : OriginalRosterCell485 p vis (raw,d))
    (rawSafe : ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    G08NominalSource521 p (reportOfOriginalApprovedJoin521 vis raw j) :=
  ⟨d,cell,rfl,j.written,by simp [reportOfOriginalApprovedJoin521,j.head],
    j.firstBinder,j.lastBinder,j.different,j.normalized,j.use,j.co,point j.actual,
    by simp [reportOfOriginalApprovedJoin521,j.demanded],point j.actualValue,
    j.center,j.center,j.center,rfl,rawSafe⟩

theorem every_actual_approved_point_join_has_where_independent_exact_local_witness_for_the_frozen_G08_goal521
    {p : FullProblem} {d : Declaration}
    (vis raw : Nat) (j : Joined p.old.state.core.current p.old.root.demand d)
    (cell : OriginalRosterCell485 p vis (raw,d))
    (safe : ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    checkFiniteNominal521 p (reportOfOriginalApprovedJoin521 vis raw j)
      [j.firstBinder,j.lastBinder,j.actualValue,j.actualValue,j.actualValue] = true := by
  have replay := an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521
    (originalApprovedJoinIsInFixedScope521 vis raw j cell safe)
  change readFiniteNominalSource521 p (reportOfOriginalApprovedJoin521 vis raw j)
    j.firstBinder j.lastBinder (point j.actualValue) = _ at replay
  dsimp only [point] at replay
  simp [checkFiniteNominal521,replay]

namespace Fixture
open ResidualScope508.AuthoredJoinFixture510
open GeneralDeclarativeWitnessJoinedFixture357 (rootDecl)

def actualOriginalNominalReport521 : G08NominalReport521 :=
  reportOfOriginalApprovedJoin521 (p:=typedActualJoinProblem510) 0 0 actualOriginalJoin510.authored.head

theorem the_existing_C518_nominal_receipt_reflects_both_binders_at_the_same_original_actual_center521 :
    actualOriginalNominalReport521.centers = [(31,10),(32,10)] ∧
    checkFiniteNominal521 typedActualJoinProblem510 actualOriginalNominalReport521 [31,32,10,10,10] = true ∧
    checkFiniteNominal521 typedActualJoinProblem510 actualOriginalNominalReport521 [31,32,7,8,10] = false ∧
    checkFiniteNominal521 typedActualJoinProblem510
      {actualOriginalNominalReport521 with centers := [(31,7),(32,8)]} [31,32,10,10,10] = false ∧
    runActualApprovedNominalBody520 approvedActualNominalWitness517 expectedApprovedNominalReport520 = true := by
  decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
