import Yulang.GeneralDeclarativeI65I74G07ReadNativeRival510
import Yulang.GeneralDeclarativeI65I74G07PinnedSourceEvents510
import Yulang.GeneralDeclarativeWitnessCoverageFixture357
import Yulang.GeneralDeclarativeWitnessModeDeclaration357

set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.NativeRivalFixture510
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 Origin Alias)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)
open GeneralDeclarativeWitnessModeDeclaration357 (declaration_ready)
open GeneralDeclarativeWitnessCovariantDescent353 (legal)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open RetainedFull445 (FullProblem liftProblem)
open Checker408 (Problem)

def offRole510 : Declaration := ⟨90,8,[.var 11],[],[],[]⟩
def rigid510 : Declaration := ⟨91,7,[.app 20 [.var 12]],[],[],[]⟩
def winner510 : Declaration := ⟨92,7,[.var 13],[],[],[]⟩

def rivalBundle510 : InputBundle :=
  ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,
    ⟨0,[⟨7,1,[]⟩,⟨8,1,[]⟩]⟩,[offRole510,rigid510,winner510]⟩

def q510 : I72.Request := ⟨[501],⟨7,[⟨5,5,5⟩],[]⟩⟩
def realOrigin510 : Origin := ⟨5,[501],.nominal 90 []⟩
def otherOrigin510 : Origin := ⟨6,[601],.nominal 90 []⟩

def rivalEnv510 := (prepare rivalBundle510).get (by decide +kernel)
def actualRivalState510 (origins : List Origin) (routes : List Alias) : GeneralDeclarativeI65.State :=
  ⟨⟨rivalEnv510,⟨⟨[],[]⟩,[]⟩,[]⟩,[],origins,routes⟩
def rivalState510 := actualRivalState510 [realOrigin510] []
def ambiguousPhysical510 := actualRivalState510 [realOrigin510,otherOrigin510] [⟨5,6,[601]⟩]
def noNativeOrigin510 := actualRivalState510 [] []

def rivalProblem510 (s : GeneralDeclarativeI65.State) : FullProblem :=
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  liftProblem (⟨⟨s,atlas⟩,q510⟩ : Problem)

def pointBindings510 : BindingRow510 := ⟨q510,1,2,[(13,⟨5,5,5⟩)]⟩

private theorem closedDeclarationChecked510 {s : GeneralDeclarativeI65.State} {d : Declaration}
    (checked : legal s.current.environment.source d = true)
    (covered : GeneralDeclarativeWitnessModeCoverage357.checkDecl s.current.environment d = true)
    (closed : d.requirements = []) :
    DeclarationChecked (authoredRegistry s.current).constructors (authoredRegistry s.current).roles d := by
  have accepted := declaration_ready (s:=s.current) ((declaration_exact ..).mp covered) checked
  refine ⟨accepted.signature,accepted.identified,accepted.produced,accepted.outputOnly,accepted.scopeOK,
    accepted.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro c atC; rw [closed] at atC; cases atC)

theorem rivalFixtureVisibleChecked510 (origins : List Origin) (routes : List Alias) :
    CheckedVisible510 (actualRivalState510 origins routes) q510 := by
  intro d atRole
  change d ∈ [rigid510,winner510] at atRole
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atRole
  rcases atRole with rfl|rfl
  · apply closedDeclarationChecked510 _ _ rfl
    · change legal rivalEnv510.source rigid510 = true; decide +kernel
    · change GeneralDeclarativeWitnessModeCoverage357.checkDecl rivalEnv510 rigid510 = true; decide +kernel
  · apply closedDeclarationChecked510 _ _ rfl
    · change legal rivalEnv510.source winner510 = true; decide +kernel
    · change GeneralDeclarativeWitnessModeCoverage357.checkDecl rivalEnv510 winner510 = true; decide +kernel

def builtFromActualRival510 (origins : List Origin) (routes : List Alias) :
    Option (OriginalSelectedFrame509 (rivalProblem510 (actualRivalState510 origins routes)) q510) :=
  let p := rivalProblem510 (actualRivalState510 origins routes)
  let source : OriginalFrameInputs510 p q510 :=
    ⟨⟨fun _ _ => ⟨0,0,0⟩,fun _ _ => 0⟩,rivalFixtureVisibleChecked510 origins routes,
      nativeRivalsAsNonPositiveReader510 _⟩
  buildFrameFromPinnedSource510 ⟨source,[none,some pointBindings510]⟩

theorem stored_native_origin_excludes_rival_and_retains_both_original_positions510 :
    (readNativeRival510 rivalState510 q510 rigid510).isSome = true ∧
    (builtFromActualRival510 [realOrigin510] []).map
      (fun f => (f.origin.visibleOrdinal,f.frame.ordinal,f.frame.decl.id)) = some (1,2,92) := by
  decide +kernel

theorem no_origin_or_multiple_routed_physical_slots_are_not_mismatch_certificates510 :
    (readNativeRival510 noNativeOrigin510 q510 rigid510).isSome = false ∧
    (readNativeRival510 ambiguousPhysical510 q510 rigid510).isSome = false := by decide +kernel

theorem known_rival_without_exact_source_evidence_cannot_be_skipped510 :
    (builtFromActualRival510 [] []).isSome = false ∧
    (builtFromActualRival510 [realOrigin510,otherOrigin510] [⟨5,6,[601]⟩]).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.NativeRivalFixture510
