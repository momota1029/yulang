import Yulang.GeneralDeclarativeI65I74G07AuthoredJoinedFrame510
import Yulang.GeneralDeclarativeWitnessJoinedFixture357

set_option maxHeartbeats 30000000
set_option maxRecDepth 45000
set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.AuthoredJoinFixture510

open GeneralDeclarativeI65 (WrittenJoinEvent381)
open GeneralDeclarations (DeclarationChecked Checked)
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessJoinedFixture357 (data layout written root rootDecl)
open GeneralDeclarativeWitnessJoinedCheck357 (replay)
open GeneralDeclarativeWitnessModeDeclaration357 (declaration_ready)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)

def executedJoin510 := (data false).get (by decide +kernel)
def originalAcceptedJoin510 :=
  (replay executedJoin510.current root written layout executedJoin510.wire).get (by decide +kernel)

def actualJoinCore510 : GeneralDeclarativeI65.State := ⟨executedJoin510.current,[],[],[]⟩
def actualJoinRequest510 : I72.Request := ⟨[191,3],root⟩

def actualOriginalJoin510 : WrittenJoinEvent381 actualJoinCore510 :=
  ⟨actualJoinRequest510,originalAcceptedJoin510.impl,originalAcceptedJoin510.kids,originalAcceptedJoin510.localRead⟩

def actualJoinProblem510 : FullProblem := liftProblem
  ⟨⟨actualJoinCore510,⟨fun _ _ _ _ => none⟩⟩,actualJoinRequest510⟩

theorem actualJoinCheckedRegistry510 : Checked (authoredRegistry actualJoinCore510.current) := by
  refine ⟨by change [92].Nodup; simp,?_⟩
  intro d present
  have same : d = rootDecl false := List.mem_singleton.mp present
  subst d
  have ready := declaration_ready (s:=actualJoinCore510.current) (d:=rootDecl false)
    ((declaration_exact ..).mp (show _ = true by decide +kernel)) (by decide +kernel)
  refine ⟨ready.signature,ready.identified,ready.produced,ready.outputOnly,ready.scopeOK,
    ready.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro _ impossible; cases impossible)

def recheckedJoinedFrame510 :=
  readActualJoinedFrame510 (p:=actualJoinProblem510) actualOriginalJoin510 actualJoinCheckedRegistry510

theorem the_existing_compiled_join_is_read_back_as_an_original_frame510 :
    recheckedJoinedFrame510.isSome = true := by decide +kernel

theorem the_join_keeps_its_original_decl_and_shared_payload_centers510 :
    recheckedJoinedFrame510.map (fun f =>
      (f.frame.decl.id,f.frame.ordinal,(f.frame.names.input 31).center,(f.frame.names.input 32).center)) =
    some (92,0,10,10) := by decide +kernel

theorem both_actual_join_spans_keep_distinct_prepared_endpoints510 :
    recheckedJoinedFrame510.map (fun f => [31,32].map fun n =>
      let c := f.frame.names.input n; (c.lower,c.center,c.upper)) =
    some [(61,10,62),(63,10,64)] := by decide +kernel

theorem the_old_compiled_body_is_not_a_substitute_for_a_missing_B6_atlas510 :
    (readActualJoinedEvent510 (p:=actualJoinProblem510) actualOriginalJoin510
      actualJoinCheckedRegistry510).isSome = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.AuthoredJoinFixture510
