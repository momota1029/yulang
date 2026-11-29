import Yulang.GeneralDeclarativeI65I74G08SignedGate518
import Yulang.GeneralDeclarativeI65I74G08AttachedFrameFixture518
import Yulang.GeneralDeclarativeWitnessModeDeclaration357

set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open RetainedFull445 (FullProblem liftProblem)
open CandidateTape485 (visible485)

def originalTwoSiteProblem518 : FullProblem := liftProblem ⟨twoSiteState517,twoSiteRequest517⟩

theorem old_name_and_descent_prepared_two_site518 :
    DeclarationReady (authoredRegistry twoSiteState517.core.current) twoSiteDeclaration517 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def originalTwoSiteReader518 : OriginalCandidateReader518 originalTwoSiteProblem518 twoSiteRows517 :=
  fun _ ord d _ =>
    (readPlainCandidateAtOriginalSlot518 (p:=originalTwoSiteProblem518) twoSiteRows517 ord d twoSiteOriginalBody518
      old_name_and_descent_prepared_two_site518 twoSitePackets518).map
        fun a => .matched (.wholePlain a)

def originalTwoSiteTape518 :=
  readActualG08Roster518 originalTwoSiteReader518 0 (visible485 originalTwoSiteProblem518)

theorem whole_plain_local_match_uses_the_actual_original_roster_and_both_positions518 :
    (originalTwoSiteTape518.bind (fun t => trySelectFromActualGate518 t (some (.allSafe [0])))).map
      (fun c => (c.visible,c.raw,c.decl.id)) = some (0,0,84) ∧
    (originalTwoSiteTape518.bind (fun t => trySelectFromActualGate518 t none)).isSome = false ∧
    (originalTwoSiteTape518.bind (fun t => trySelectFromActualGate518 t (some (.recursive [0])))).isSome = false ∧
    (originalTwoSiteTape518.bind (fun t => trySelectFromActualGate518 t (some (.allSafe [])))).isSome = false := by
  decide +kernel

def alternatePlainDecl518 : Declaration := {twoSiteDeclaration517 with id := 85}
def twoCompetingBundle518 : InputBundle :=
  ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,⟨0,[⟨7,2,[]⟩]⟩,
    [twoSiteDeclaration517,alternatePlainDecl518]⟩

def twoCompetingEnv518 := (prepare twoCompetingBundle518).get (by decide +kernel)
def twoCompetingCore518 : GeneralDeclarativeI65.State :=
  {twoSiteState517.core with current := {twoSiteState517.core.current with environment := twoCompetingEnv518}}
def twoCompetingProblem518 : FullProblem :=
  liftProblem ⟨⟨twoCompetingCore518,⟨fun _ _ _ _ => none⟩⟩,twoSiteRequest517⟩

def firstCompetingFrame518 : AuthoredBodyFrame393 twoCompetingCore518 twoSiteRequest517 :=
  ⟨0,twoSiteDeclaration517,rfl,by decide +kernel,twoSiteOriginalBody518.placement,twoIndependentBodyCaptures518⟩
def secondCompetingFrame518 : AuthoredBodyFrame393 twoCompetingCore518 twoSiteRequest517 :=
  ⟨1,alternatePlainDecl518,rfl,by decide +kernel,twoSiteOriginalBody518.placement,twoIndependentBodyCaptures518⟩

theorem prepared_first_competing518 :
    DeclarationReady (authoredRegistry twoCompetingCore518.current) twoSiteDeclaration517 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem prepared_second_competing518 :
    DeclarationReady (authoredRegistry twoCompetingCore518.current) alternatePlainDecl518 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def secondCompetingPackets518 : List PlainArgumentPacket518 :=
  twoSitePackets518.map (fun x => ({x.1 with declaration := 1},x.2))

def twoCompetingReader518 (omitSecond : Bool) :
    OriginalCandidateReader518 twoCompetingProblem518 twoSiteRows517 :=
  fun _ ord d _ =>
    let hit := if ord = 0 then
      readPlainCandidateAtOriginalSlot518 (p:=twoCompetingProblem518) twoSiteRows517 ord d firstCompetingFrame518
        prepared_first_competing518 twoSitePackets518
    else if omitSecond then none
    else
      readPlainCandidateAtOriginalSlot518 (p:=twoCompetingProblem518) twoSiteRows517 ord d secondCompetingFrame518
        prepared_second_competing518 secondCompetingPackets518
    hit.map (fun c => .matched (.wholePlain c))

def twoCompetingTape518 (omitSecond : Bool) :=
  readActualG08Roster518 (twoCompetingReader518 omitSecond) 0 (visible485 twoCompetingProblem518)

theorem two_real_matches_are_not_unique_and_one_omitted_match_is_not_an_assessment518 :
    ((twoCompetingTape518 false).map fun t => t.positiveCells.map (fun c => (c.visible,c.raw,c.decl.id))) =
        some [(0,0,84),(1,1,85)] ∧
    ((twoCompetingTape518 false).bind
      (fun t => trySelectFromActualGate518 t (some (.allSafe [0,1])))).isSome = false ∧
    (twoCompetingTape518 true).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
