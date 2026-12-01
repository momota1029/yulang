import Yulang.GeneralDeclarativeI65I74G09SiblingSourceFixture523

set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508
open WholeMerge517
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate DeepHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open PreparedDeclarations463 (CheckedTable)

def g09SiblingAt523 (rows : List (RetainedEquation g09SiblingState523)) : FullProblem :=
  ⟨⟨g09SiblingState523,rows⟩,g09SiblingFocus523⟩
def g09SiblingSourceTable523 : Table := ⟨g09SiblingCore523.current.ordinary.equations,[],[]⟩
def g09SiblingAttach523 : Attached g09SiblingCore523.current.ordinary g09SiblingSourceTable523 :=
  (attach _ _).get (by decide +kernel)
def g09SiblingLedger523 (rows : List (RetainedEquation g09SiblingState523)) :
    SourceLedger502 (g09SiblingAt523 rows) where
  done := (· ∈ g09SiblingSourceTable523.released)
  backed := support g09SiblingAttach523
  table := g09SiblingSourceTable523
  frames := []
  tableAttached := ⟨g09SiblingAttach523⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff g09SiblingAttach523 e).symm

private theorem g09SiblingMergedReady523 : DeclarationReady (authoredRegistry g09SiblingCore523.current) g09MergedDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
private theorem g09SiblingGroundReady523 : DeclarationReady (authoredRegistry g09SiblingCore523.current) g09GroundDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
private theorem g09SiblingSingleReady523 : DeclarationReady (authoredRegistry g09SiblingCore523.current) g09SingleDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def g09SiblingChecked523 : CheckedTable g09SiblingCore523.current :=
  ⟨g09Order522 false,fun d listed => by
    simp only [g09Order522,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl
    · exact g09SiblingMergedReady523
    · exact g09SiblingGroundReady523
    · exact g09SiblingSingleReady523⟩

def g09SiblingFocusFrame523 : AuthoredBodyFrame393 g09SiblingCore523 g09SiblingFocus523 :=
  ⟨2,g09MergedDecl522,rfl,by decide +kernel,unusedPlacement403,fun _ => point 1⟩
private theorem g09SiblingGroundHead523 :
    DeepHead g09SiblingCore523 (fun _ => point 1) (point 0) (.variant 20 (.app 9 [])) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.primitive (.scalar .int) []),rfl,.direct (.structural ?_)⟩
  exact .variant (child := 1) (by decide +kernel)
    (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by decide +kernel) (fun i => Fin.elim0 i))
private theorem g09SiblingSingleHead523 :
    DeepHead g09SiblingCore523 (fun _ => point 1) (point 0) (.variant 20 (.var 22)) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.variable 22),rfl,.direct (.structural ?_)⟩
  exact .variant (by decide +kernel) (.capture (.refl _) (.refl _))
def g09SiblingGroundCandidate523 : AuthoredCandidate g09SiblingCore523 g09SiblingFocus523 g09GroundDecl522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09SiblingGroundReady523.signature,.ordered _ (.cons g09SiblingGroundHead523 .nil)⟩
def g09SiblingSingleCandidate523 : AuthoredCandidate g09SiblingCore523 g09SiblingFocus523 g09SingleDecl522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09SiblingSingleReady523.signature,.ordered _ (.cons g09SiblingSingleHead523 .nil)⟩

def g09SiblingReport523 : G08PlainReport521 :=
  {g09PlainReport522 false with localReport := {(g09PlainReport522 false).localReport with declaration := 2}}
def g09SiblingReadCandidates523 (rows : List (RetainedEquation g09SiblingState523))
    (omitGround : Bool := false) : G09OriginalReader522 (g09SiblingLedger523 rows) := fun i raw d seat =>
  if d = g09MergedDecl522 then
    checkedGroupedG09Assessment522 (g09SiblingLedger523 rows) g09SiblingFocusFrame523
      g09SiblingMergedReady523 i raw d seat [(.inl g09SiblingReport523,[1,1,1,0])]
  else if same : g09GroundDecl522 = d then
    if omitGround then none else some (.originalMatch (.legacy (same ▸ g09SiblingGroundCandidate523)))
  else if same : g09SingleDecl522 = d then some (.originalMatch (.legacy (same ▸ g09SiblingSingleCandidate523)))
  else none

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
