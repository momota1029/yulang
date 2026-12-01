import Yulang.GeneralDeclarativeI65I74G09ThreeSourceFixture522
import Yulang.GeneralDeclarativeI65I74G09FiniteGroupedInput522

set_option maxHeartbeats 56000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open RetainedFull445 (FullProblem liftProblem)
open WholeMerge517
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate DeepHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def g09OffRoleRaw522 : Declaration := ⟨99,8,[],[],[],[]⟩
def g09ScalarBundle522 : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[],9⟩,.primitive (.scalar .int)⟩,
    ⟨10,some ⟨[],10⟩,.primitive (.scalar .str)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨1,[⟨7,1,[(70,none)]⟩,⟨8,0,[]⟩]⟩,g09OffRoleRaw522 :: g09Order522 false⟩
def g09ScalarEnv522 := (prepare g09ScalarBundle522).get (by decide +kernel)
def g09ScalarCore522 : GeneralDeclarativeI65.State :=
  ⟨⟨g09ScalarEnv522,⟨⟨[],[]⟩,[g09TagRow522,OpenTail414.intRow 1]⟩,[]⟩,[],
    [⟨0,[44],PlainMerged416.originX6 20 1⟩,⟨1,[44,0],X6Ambiguous417.integerOriginSyntax⟩],[]⟩
def g09ScalarProblem522 : FullProblem :=
  liftProblem ⟨⟨g09ScalarCore522,⟨fun _ _ _ _ => none⟩⟩,g09Seek522 false⟩
def g09ScalarSourceTable522 : Table := ⟨g09ScalarCore522.current.ordinary.equations,[],[]⟩
def g09ScalarAttached522 : Attached g09ScalarCore522.current.ordinary g09ScalarSourceTable522 :=
  (attach _ _).get (by decide +kernel)
def g09ScalarLedger522 : SourceLedger502 g09ScalarProblem522 where
  done := (· ∈ g09ScalarSourceTable522.released)
  backed := support g09ScalarAttached522
  table := g09ScalarSourceTable522
  frames := []
  tableAttached := ⟨g09ScalarAttached522⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff g09ScalarAttached522 e).symm

theorem g09ScalarMergedReady522 : DeclarationReady (authoredRegistry g09ScalarCore522.current) g09MergedDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem g09ScalarGroundReady522 : DeclarationReady (authoredRegistry g09ScalarCore522.current) g09GroundDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)
theorem g09ScalarSingleReady522 : DeclarationReady (authoredRegistry g09ScalarCore522.current) g09SingleDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def g09ScalarChecked522 : CheckedTable g09ScalarCore522.current :=
  ⟨g09Order522 false,fun d listed => by
    simp only [g09Order522,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl
    · exact g09ScalarMergedReady522
    · exact g09ScalarGroundReady522
    · exact g09ScalarSingleReady522⟩

def g09ScalarPlainFrame522 : AuthoredBodyFrame393 g09ScalarCore522 (g09Seek522 false) :=
  ⟨1,g09MergedDecl522,rfl,by decide +kernel,unusedPlacement403,fun _ => point 1⟩
theorem g09ScalarGroundHead522 :
    DeepHead g09ScalarCore522 (fun _ => point 1) (point 0) (.variant 20 (.app 9 [])) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.primitive (.scalar .int) []),rfl,.direct (.structural ?_)⟩
  exact .variant (child := 1) (by decide +kernel)
    (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by decide +kernel) (fun i => Fin.elim0 i))
theorem g09ScalarSingleHead522 :
    DeepHead g09ScalarCore522 (fun _ => point 1) (point 0) (.variant 20 (.var 22)) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.variable 22),rfl,.direct (.structural ?_)⟩
  exact .variant (by decide +kernel) (.capture (.refl _) (.refl _))
def g09ScalarGroundCandidate522 : AuthoredCandidate g09ScalarCore522 (g09Seek522 false) g09GroundDecl522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09ScalarGroundReady522.signature,.ordered _ (.cons g09ScalarGroundHead522 .nil)⟩
def g09ScalarSingleCandidate522 : AuthoredCandidate g09ScalarCore522 (g09Seek522 false) g09SingleDecl522 :=
  ⟨by decide +kernel,(GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    g09ScalarSingleReady522.signature,.ordered _ (.cons g09ScalarSingleHead522 .nil)⟩
def g09ScalarPlainReport522 : G08PlainReport521 :=
  {g09PlainReport522 false with localReport :=
    {(g09PlainReport522 false).localReport with declaration := 1}}
def g09ScalarSourceReader522 : G09OriginalReader522 g09ScalarLedger522 := fun i raw d seat =>
  if d = g09MergedDecl522 then
    checkedGroupedG09Assessment522 g09ScalarLedger522 g09ScalarPlainFrame522 g09ScalarMergedReady522 i raw d
      seat [(.inl g09ScalarPlainReport522,[1,1,1,0])]
  else if same : g09GroundDecl522 = d then some (.originalMatch (.legacy (same ▸ g09ScalarGroundCandidate522)))
  else if same : g09SingleDecl522 = d then some (.originalMatch (.legacy (same ▸ g09ScalarSingleCandidate522)))
  else none

/-- The scalar is an opaque leaf for structural observations. Do not
make up a signature such as exactEmpty for it. The actual Int match is
proved by the separate original source head above. -/
def g09ScalarPositions522 : Positions 4 := {g09Positions522 with signs := [.variant 20]}
def g09ScalarSigned522 :=
  produceOpenSignedReceipt519 g09ScalarProblem522 g09ScalarChecked522 g09ScalarPositions522 g09Rel522 g09Permit522

def g09ActualScalarAmbiguity522 : Option (List (Nat × Bool) × Bool) := do
  let (coords,receipt) ← g09ScalarSigned522
  let bits ← readOpenSignedRoster519 g09ScalarProblem522 g09ScalarChecked522 g09ScalarPositions522
    g09Rel522 coords g09Permit522 receipt
  pure (bits,checkOriginalSignedG09Ambiguity522 g09ScalarSourceReader522 .stableFileEnd
    g09ScalarChecked522 g09ScalarPositions522 g09Rel522 coords g09Permit522 receipt [57,58,59] X6Ambiguous417.report417)

theorem actual_int_ground_and_two_distinct_plain_shapes_can_be_stably_ambiguous_without_a_fake_scalar_sign522 :
    g09ActualScalarAmbiguity522 = some ([(1,false),(2,false),(3,false)],true) := by decide +kernel

theorem an_off_role_raw_declaration_does_not_appear_in_the_diagnostic_or_compress_the_authored_ordinals522 :
    ((readG09OriginalRoster522 g09ScalarSourceReader522 0 (visible485 g09ScalarProblem522)).map
      fun t => (t.canonicalIds,t.rawOrdinals)) = some ([57,58,59],[1,2,3]) ∧
    (do
      let (coords,receipt) ← g09ScalarSigned522
      let first ← receipt.authoredTape.head?
      pure (checkOriginalSignedG09Ambiguity522 g09ScalarSourceReader522 .stableFileEnd
        g09ScalarChecked522 g09ScalarPositions522 g09Rel522 coords g09Permit522
        {receipt with authoredTape := (0,first.2)::receipt.authoredTape.drop 1}
        [57,58,59] X6Ambiguous417.report417)) = some false := by
  decide +kernel

def g09ActualIntModel522 : I72.Model :=
  ⟨fun n => (if n = 0 then CommonNominalFullCarrier.variant 20 (.base .int) else .base .int,Common.rowEmpty),
    fun _ => none,fun n => if n = 0 then some (PlainMerged416.originX6 20 1) else
      if n = 1 then some X6Ambiguous417.integerOriginSyntax else none⟩

theorem the_actual_scalar_g09_case_has_a_real_old_fitting_model522 :
    Fits g09ScalarProblem522.old.state g09ActualIntModel522 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ no; cases no
  · intro _ no; cases no
  · intro row seen
    change row ∈ [g09TagRow522,OpenTail414.intRow 1] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl <;> exact eqv_refl _
  · intro _ no; cases no
  · intro row seen
    change row ∈ [_,_] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl <;> rfl

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
