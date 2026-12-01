import Yulang.GeneralDeclarativeI65I74SignedAuthorityPrefilter560
import Yulang.GeneralDeclarativeWitnessVarianceFixtures357
import Yulang.GeneralDeclarativeI65I74FullState444

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarations (Declaration)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open ObservationAlternatives473 (Positions)
open ObservationRawAlias471 (ClassWire)
open List410 (ExactEscapeWire)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open PreparedDeclarations463 (CertificateProtocol prepareTable)
open LiteralVisits473 (Checkpoint)
open GeneralDeclarativeWitnessNativeValue360 (Write)
open GeneralDeclarativeWitnessOrigins350 (Table)
open InputCoordinates475 (SamePhaseInputObservation478)

def empty560 : Expr := .primitive .emptyRecord []
def firstRow560 : Equation :=
  ⟨4, .record 30 (.record 40 (.variable 5) empty560) empty560⟩
def childRow560 : Equation := ⟨5, .record 40 (.variable 5) empty560⟩
def secondRow560 : Equation := ⟨9, .record 51 (.variable 9) empty560⟩

def declaration560 : Declaration := ⟨218, 19,
  [.record 30 (.record 40 (.var 3) (.app 9 [])) (.app 9 []), .var 8], [], [], []⟩

def testProblem560 : Option FullProblem := do
  let bodies := GeneralDeclarativeWitnessVarianceFixtures357.source
  let graph ← compile bodies
  let auth ← GeneralSourceMetadataBareBundle291.compile
    (let catalogue : List Row := [⟨9, some ⟨[],9⟩, .primitive .emptyRecord⟩,
      ⟨20, some ⟨[.type],20⟩, .unclassified⟩, ⟨8, some ⟨[.type,.type],8⟩, .primitive .pair⟩]
     ⟨⟨.absent,catalogue⟩,⟨.absent,catalogue⟩,⟨0,[⟨19,2,[]⟩]⟩,[declaration560]⟩)
  let env : Environment := ⟨3,2,0,bodies,graph,auth⟩
  let core : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,[firstRow560,childRow560,secondRow560]⟩,[]⟩,
      List.replicate 20 [] ++ [[⟨.value,.covariant⟩]], [], []⟩
  let atlas : B6OccurrenceAtlas401 core := ⟨fun _ _ _ _ => none⟩
  pure (liftProblem ⟨⟨core,atlas⟩,⟨[71,2],⟨19,[point 4,point 9],[]⟩⟩⟩)

def problem560 : FullProblem := testProblem560.get (by decide +kernel)

def singletonClass560 (n : Nat) : ClassWire :=
  ⟨[(n,.same)], ⟨(List.range 10).map (fun k => if k = n then 1 else 0),[1,0]⟩⟩

def positions560 : Positions 7 :=
  ⟨#v[⟨.logical 4,0⟩,⟨.rowPos 0 [.field 30],0⟩,⟨.logical 5,1⟩,
      ⟨.rowPos 0 [],0⟩,⟨.rowPos 1 [],1⟩,⟨.logical 9,2⟩,⟨.rowPos 2 [],2⟩],
    [.record [30],.record [40],.record [51]],
    #v[singletonClass560 4,singletonClass560 4,singletonClass560 5,
      singletonClass560 4,singletonClass560 5,singletonClass560 9,singletonClass560 9]⟩

def pairs560 : List (Fin 7 × Fin 7) :=
  [(0,0),(0,3),(3,0),(3,3),(1,1),(2,2),(2,4),(4,2),(4,4),(5,5),(5,6),(6,5),(6,6)]

def measuredTable560 : CertificateProtocol problem560.old.state.core.current where
  Data := Unit
  verify d _ := decide (d = declaration560)
  sound := by
    intro d _ yes
    obtain rfl : d = declaration560 := of_decide_eq_true yes
    have test : RecordTrail455.localAuthorBits problem560.old.state.core.current.environment declaration560 = true := by
      decide +kernel
    obtain ⟨cover,sig,id,prod,only,scope⟩ := (RecordTrail455.local_author_bits_exact455 ..).mp test
    refine ⟨sig,id,prod,only,scope,GeneralDeclarativeWitnessModeDeclaration357.scoped_decl cover,?_⟩
    intro c h; cases h

def declarations560 := (prepareTable measuredTable560 [(declaration560,())]).get (by decide +kernel)

def firstProof560 : Checkpoint 7 :=
  ⟨0, 3, 2, ⟨#v[0,1,2], #v[.structural 0 [1],.structural 1 [2],.structural 1 [2]], 0⟩,
    ⟨#v[0,1,1], #v[.structural 0 [1],.structural 1 [1]]⟩⟩

def innerProof560 : Checkpoint 7 :=
  ⟨1, 2, 1, ⟨#v[1,2], #v[.structural 1 [1],.structural 1 [1]], 0⟩,
    ⟨#v[0,0], #v[.structural 1 [0]]⟩⟩

def originalRoute560 : RouteWire 7 :=
  ⟨0,0,⟨firstProof560,[(⟨.field 30,[.payload]⟩,innerProof560)]⟩⟩

def authorizedTable560 : Table := ⟨[firstRow560],[],[]⟩
def authorInput560 : AuthoredIssueData := ⟨authorizedTable560,⟨0,[⟨0,0⟩],[.payload]⟩,0⟩
def authBasis560 : PriorPhase := ⟨authorizedTable560,[],some [⟨0,0⟩]⟩
def authoredWire560 : InputInspectionWire 7 := ⟨originalRoute560,.authored authorInput560⟩
def localReport560 : SamePhaseInputObservation478 :=
  ⟨⟨[71,2],218,0⟩,0,⟨[.payload],[.field 30],.rowPos 0 [.field 30],true⟩⟩

def authorityProbe560 (basis : PriorPhase) (report : SamePhaseInputObservation478) : Bool :=
  signedAuthorityPrefilter560 problem560 declarations560 positions560 pairs560 basis report authoredWire560

def absentReads560 : InputInspectionWire 7 :=
  ⟨originalRoute560,.authored {authorInput560 with references := {authorInput560.references with reads := []}}⟩

#guard !(signedAuthorityPrefilter560 problem560 declarations560 positions560 pairs560
  {authBasis560 with recordedReads := none} localReport560 absentReads560)

def storedWrite560 : Write := ⟨⟨⟨[33,1],19,410,3⟩,0,0,0,4,0⟩,.leaf 4⟩
def releaseData560 : ReleasedIssueData := ⟨storedWrite560,0⟩
def completedBasis560 : PriorPhase :=
  ⟨authorizedTable560,[⟨77,0,firstRow560,storedWrite560,0⟩],none⟩

def associationProbe560 (basis : PriorPhase) (data : ReleasedIssueData) : Bool :=
  checksPhysicalAssociation560 problem560 positions560 basis originalRoute560 data

#guard authorityProbe560 authBasis560 localReport560
#guard !(authorityProbe560 {authBasis560 with recordedReads := some [⟨1,0⟩]} localReport560)
#guard !(authorityProbe560 {authBasis560 with authors := ⟨[],[],[]⟩} localReport560)
#guard !(authorityProbe560 authBasis560 {localReport560 with
  frame := {localReport560.frame with sourceOrdinal := 1}})
#guard associationProbe560 completedBasis560 releaseData560
#guard !(associationProbe560 authBasis560 releaseData560)
#guard !(associationProbe560 completedBasis560 {releaseData560 with originOrdinal := 1})
#guard !(associationProbe560 {completedBasis560 with
  completed := [⟨77,2,firstRow560,storedWrite560,0⟩]} releaseData560)

theorem actual_first_root_passes560 :
    canonicalSignedRootBit560 problem560.old.state.core positions560 pairs560 0 = some false := by
  decide +kernel

theorem actual_second_root_is_returning560 :
    canonicalSignedRootBit560 problem560.old.state.core positions560 pairs560 5 = some true := by
  decide +kernel

theorem actual_second_request_root_blocks_the_signed_diagnostic560 :
    acceptsSignedRootIndices560 problem560 positions560 pairs560 [0,5] = false := by
  decide +kernel

#guard allCanonicalSignedRoots560 problem560.old.state.core positions560 pairs560 [4] [0]
#guard canonicalSignedRootBit560 problem560.old.state.core positions560 pairs560 1 == some true
#guard !(acceptsSignedRootIndices560 problem560 positions560 pairs560 [0])
#guard !(acceptsSignedRootIndices560 problem560 positions560 pairs560 [0,0])
#guard !(acceptsSignedRootIndices560 problem560 positions560 pairs560 [5,0])
#guard canonicalSignedRootBit560 problem560.old.state.core positions560 [] 0 == none

#print axioms fixed_g04_entry_holds_propositionally560
#print axioms signed_entry_existence_witness_exact560
#print axioms exact_signed_wire_retains_its_terminal_trail_and_all_original_models560
#print axioms an_exact_input_issues_a_finite_accepted_wire_with_the_same_roots560
#print axioms canonical_signed_root_bit_exact560
#print axioms canonical_signed_root_safe_exact560
#print axioms all_canonical_signed_roots_exact560
#print axioms request_signed_root_indices_exact560
#print axioms compare_author_tables_exact560
#print axioms compare_signed_reports_exact560
#print axioms faithful_signed_inputs_pass_their_physical_authority_prefilter560
#print axioms exact_signed_input_passes_the_full_data_prefilter560
#print axioms a_rejected_signed_prefilter_has_no_original_accepted_event560
#print axioms a_release_cannot_pass_with_no_completed_association560
#print axioms actual_first_root_passes560
#print axioms actual_second_root_is_returning560
#print axioms actual_second_request_root_blocks_the_signed_diagnostic560

end Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560
