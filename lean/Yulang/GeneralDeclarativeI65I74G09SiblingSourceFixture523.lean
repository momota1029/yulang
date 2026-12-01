import Yulang.GeneralDeclarativeI65I74G09SiblingEpoch523
import Yulang.GeneralDeclarativeI65I74G09ScalarGroundFixture522

set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508
open WholeMerge517
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate CandidateTape SelectedHeadOrigin395 SourceHead DeepHead B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessConstructorModes357 (Use readUse)
open GeneralDeclarativeHead320 (Equation)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open CommonRoleOutermostResolver (Dictionary)

def g09SiblingBody523 : GeneralDeclarations.Equation := ⟨93,76,.app 9 []⟩
def g09SiblingOwnerDecl523 : Declaration :=
  ⟨61,8,[.variant 40 (.var 44)],[
    ⟨1,7,[.var 44],[⟨90,70,.app 10 []⟩]⟩,
    ⟨2,9,[.var 44],[⟨91,76,.app 9 []⟩]⟩
  ],[],[]⟩
def g09SiblingWriterDecl523 : Declaration :=
  ⟨62,9,[.var 45],[],[g09SiblingBody523],[]⟩

def g09SiblingBundle523 : InputBundle :=
  let tags : List Row := [⟨9,some ⟨[],9⟩,.primitive (.scalar .int)⟩,
    ⟨10,some ⟨[],10⟩,.primitive (.scalar .str)⟩]
  ⟨⟨.absent,tags⟩,⟨.absent,tags⟩,⟨1,[⟨7,1,[(70,none)]⟩,⟨8,1,[]⟩,⟨9,1,[(76,none)]⟩]⟩,
    g09SiblingOwnerDecl523 :: g09SiblingWriterDecl523 :: g09Order522 false⟩

def g09SiblingEnv523 := (prepare g09SiblingBundle523).get (by decide +kernel)
def g09SiblingOuterRow523 : Equation := PlainMerged416.variantRow416 2 40 0
def g09SiblingCore523 : GeneralDeclarativeI65.State :=
  ⟨⟨g09SiblingEnv523,⟨⟨[],[]⟩,[g09TagRow522,OpenTail414.intRow 1,g09SiblingOuterRow523]⟩,[]⟩,[],
    [⟨0,[44],PlainMerged416.originX6 20 1⟩,⟨1,[44,0],X6Ambiguous417.integerOriginSyntax⟩],[]⟩

def g09SiblingOwner523 : I72.Request := ⟨[810],⟨8,[point 2],[]⟩⟩
def g09SiblingFocus523 : I72.Request := ⟨[810,0],⟨7,[point 0],[⟨70,80⟩]⟩⟩
def g09SiblingWriter523 : I72.Request := ⟨[810,1],⟨9,[point 0],[⟨76,89⟩]⟩⟩
def g09SiblingIntUse523 : Use g09SiblingCore523.current.environment 9 0 :=
  (readUse _ 9 0).get (by decide +kernel)
def g09SiblingIntPlan523 : B6MixedRhs401 g09SiblingCore523 false
    (normalize (bodyPattern (.explicit g09SiblingBody523))) :=
  .scalar 9 .int g09SiblingIntUse523 rfl
def g09SiblingAtlas523 : B6OccurrenceAtlas401 g09SiblingCore523 :=
  ⟨fun q raw k body =>
    letI := requestEq509
    if q = g09SiblingWriter523 ∧ raw = 1 ∧ k.val = 0 then
      if same : (.explicit g09SiblingBody523 : Body) = body then some (same ▸ g09SiblingIntPlan523) else none
    else none⟩
def g09SiblingState523 : I72.State := ⟨g09SiblingCore523,g09SiblingAtlas523⟩
def g09SiblingProblem523 : FullProblem := liftProblem ⟨g09SiblingState523,g09SiblingFocus523⟩

def g09SiblingOwnerFrame523 : AuthoredBodyFrame393 g09SiblingCore523 g09SiblingOwner523 :=
  ⟨0,g09SiblingOwnerDecl523,rfl,by decide +kernel,
    ⟨fun _ _ => point 0,fun i _ => if i.id = 1 then 80 else 89⟩,fun _ => point 0⟩

def g09SiblingWriterFrame523 : AuthoredBodyFrame393 g09SiblingCore523 g09SiblingWriter523 :=
  ⟨1,g09SiblingWriterDecl523,rfl,by decide +kernel,unusedPlacement403,fun _ => point 0⟩

def g09SiblingOwnerHead523 : SourceHead g09SiblingCore523 g09SiblingOwner523 g09SiblingOwnerDecl523 := by
  refine .ordered (fun _ => point 0) (.cons (.ordinary
    ⟨⟨.refl _, .refl _⟩,.variant 40 (.variable 44),rfl,.direct (.structural ?_)⟩) .nil)
  exact .variant (child := 0) (by decide +kernel) (.capture (.refl _) (.refl _))

def g09SiblingWriterHead523 : SourceHead g09SiblingCore523 g09SiblingWriter523 g09SiblingWriterDecl523 :=
  .ordered (fun _ => point 0) (.cons (.ordinary
    ⟨⟨.refl _, .refl _⟩,.variable 45,rfl,.direct (.structural (.capture (.refl _) (.refl _)))⟩) .nil)

def g09SiblingOwnerEvent523 : Event g09SiblingState523 g09SiblingOwner523 :=
  ⟨g09SiblingOwnerFrame523,g09SiblingOwnerHead523,fun i => Fin.elim0 i⟩

def g09SiblingWriterEvent523 : Event g09SiblingState523 g09SiblingWriter523 where
  frame := g09SiblingWriterFrame523
  head := g09SiblingWriterHead523
  outputs i :=
    ⟨.explicit g09SiblingBody523,
     by have h : i = ⟨0,by decide⟩ := Fin.eq_of_val_eq (by
          change i.val = 0
          have k := i.isLt
          change i.val < 1 at k
          omega)
        subst i
        exact .explicit g09SiblingBody523 List.mem_cons_self rfl,
     g09SiblingIntPlan523,
     by
        change g09SiblingAtlas523.read g09SiblingWriter523 1 i (.explicit g09SiblingBody523) = some g09SiblingIntPlan523
        simp [g09SiblingAtlas523],
     .scalar 9 .int g09SiblingIntUse523 rfl,rfl⟩

theorem the_actual_g09_owner_expands_to_the_literal_focal_and_writing_siblings523 :
    g09SiblingOwnerEvent523.kids = [g09SiblingFocus523,g09SiblingWriter523] := by
  rfl


private theorem ownerClause_capture_stable523
    (q : GeneralDeclarations.Clause) (h : q ∈ g09SiblingOwnerDecl523.requirements) :
    GeneralDeclarationPatterns.StableSmaller g09SiblingOwnerDecl523.head q.arguments := by
  simp [g09SiblingOwnerDecl523] at h
  rcases h with rfl|rfl
  all_goals
    intro cap
    unfold GeneralDeclarationPatterns.Smaller
    simp only [g09SiblingOwnerDecl523,GeneralDeclarationPatterns.substArgs,
      GeneralDeclarationPatterns.Pattern.subst,GeneralDeclarationPatterns.counted,
      GeneralDeclarationPatterns.normalizeArgs,GeneralDeclarationPatterns.normalize,
      GeneralDeclarationPatterns.encodeArgs,GeneralDeclarationPatterns.Pattern.encode,
      Roles.argsSize,Roles.Term.size,Roles.argsOccurrences,Roles.Term.occurrences]
    exact ⟨by omega,fun _ => by omega⟩

private theorem ownerReady523 :
    DeclarationReady (authoredRegistry g09SiblingCore523.current) g09SiblingOwnerDecl523 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

private theorem writerReady523 :
    DeclarationReady (authoredRegistry g09SiblingCore523.current) g09SiblingWriterDecl523 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

private theorem siblingOwnerChecked523 :
    DeclarationChecked (authoredRegistry g09SiblingCore523.current).constructors
      (authoredRegistry g09SiblingCore523.current).roles g09SiblingOwnerDecl523 := by
  refine ⟨ownerReady523.signature,ownerReady523.identified,ownerReady523.produced,ownerReady523.outputOnly,
    ownerReady523.scopeOK,ownerReady523.constructorScoped,?_,?_,?_,ownerClause_capture_stable523⟩
  · intro c hc
    simp [g09SiblingOwnerDecl523] at hc
    rcases hc with rfl|rfl
    all_goals (exact ⟨rfl,rfl⟩)
  · intro c hc
    simp [g09SiblingOwnerDecl523] at hc
    rcases hc with rfl|rfl
    all_goals exact (GeneralDeclarationPatterns.checkSmaller_exact ..).mp (by decide +kernel)
  · intro c hc
    simp [g09SiblingOwnerDecl523] at hc
    rcases hc with rfl|rfl <;> rfl

private theorem siblingWriterChecked523 :
    DeclarationChecked (authoredRegistry g09SiblingCore523.current).constructors
      (authoredRegistry g09SiblingCore523.current).roles g09SiblingWriterDecl523 := by
  refine ⟨writerReady523.signature,writerReady523.identified,writerReady523.produced,writerReady523.outputOnly,
    writerReady523.scopeOK,writerReady523.constructorScoped,?_,?_,?_,?_⟩
  all_goals (intro c hc; cases hc)

private def g09SiblingOwnerCandidate523 :
    AuthoredCandidate g09SiblingCore523 g09SiblingOwner523 g09SiblingOwnerDecl523 :=
  ⟨by decide +kernel,(declaration_exact ..).mp (by decide +kernel),ownerReady523.signature,g09SiblingOwnerHead523⟩

private def g09SiblingWriterCandidate523 :
    AuthoredCandidate g09SiblingCore523 g09SiblingWriter523 g09SiblingWriterDecl523 :=
  ⟨by decide +kernel,(declaration_exact ..).mp (by decide +kernel),writerReady523.signature,g09SiblingWriterHead523⟩

private theorem g09SiblingOwnerRawSafe523 : ¬ RootCycle g09SiblingState523 g09SiblingOwner523 := by
  intro h
  have no : OpenTail414.checkRawDemandCycle496 g09SiblingCore523.current.ordinary g09SiblingOwner523.demand = false :=
    by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((OpenTail414.check_raw_demand_cycle_exact496 ..).mpr h))

private theorem g09SiblingWriterRawSafe523 : ¬ RootCycle g09SiblingState523 g09SiblingWriter523 := by
  intro h
  have no : OpenTail414.checkRawDemandCycle496 g09SiblingCore523.current.ordinary g09SiblingWriter523.demand = false :=
    by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((OpenTail414.check_raw_demand_cycle_exact496 ..).mpr h))

def g09SiblingOwnerSelected523 (p : FullProblem) (same : p.state.base = g09SiblingState523) :
    SelectedEvent508 (p:=p) (same.symm ▸ g09SiblingOwnerEvent523) := by
  obtain ⟨⟨s,rows⟩,q⟩ := p
  change s = g09SiblingState523 at same
  subst s
  exact ⟨.next (.matched g09SiblingOwnerCandidate523) .nil,⟨g09SiblingOwnerRawSafe523,rfl,rfl⟩,
    ⟨g09SiblingOwnerCandidate523,0,0,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨siblingOwnerChecked523,fun _ _ => rfl⟩,g09SiblingOwnerRawSafe523⟩

def g09SiblingWriterSelected523 (p : FullProblem) (same : p.state.base = g09SiblingState523) :
    SelectedEvent508 (p:=p) (same.symm ▸ g09SiblingWriterEvent523) := by
  obtain ⟨⟨s,rows⟩,q⟩ := p
  change s = g09SiblingState523 at same
  subst s
  exact ⟨.next (.matched g09SiblingWriterCandidate523) .nil,⟨g09SiblingWriterRawSafe523,rfl,rfl⟩,
    ⟨g09SiblingWriterCandidate523,0,1,.here _ _,rfl,rfl⟩,rfl,rfl,
    ⟨siblingWriterChecked523,fun _ _ => rfl⟩,g09SiblingWriterRawSafe523⟩

def g09SiblingCatalogue523 (p : FullProblem) (same : p.state.base = g09SiblingState523) :
    ReadActualEvents509 p := by
  obtain ⟨⟨s,rows⟩,q⟩ := p
  change s = g09SiblingState523 at same
  subst s
  exact readOriginalEventTable509 [
    ⟨g09SiblingOwner523,g09SiblingOwnerEvent523,g09SiblingOwnerSelected523 _ rfl⟩,
    ⟨g09SiblingWriter523,g09SiblingWriterEvent523,g09SiblingWriterSelected523 _ rfl⟩]

def g09SiblingWire523 : ForestCode509 := .cons (.node 1 .nil) .nil

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
