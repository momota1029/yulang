import Yulang.GeneralDeclarativeI65I74G06FixedGoal500
import Yulang.GeneralDeclarativeI65I74G06TwoRoleCompletion498
import Yulang.GeneralDeclarativeI65I74RefPositionSource441

set_option maxHeartbeats 15000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
open GeneralDeclarativeI65 (Origin Alias AuthoredBodyFrame393 B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (TyTerm)
open RefPositions441 (layout rowCov valueInv)
open RetainedFull445 (liftProblem FullProblem)
open OpenTail414.SpecX4 (spanRoots494 spanOrigins494 tripletReportTable496)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open Checker408 (Problem)

/-- Second head has real row-covariant and value-invariant syntax. -/
def sourceModes500 : Source 3 1 1 :=
  ⟨[⟨9,[(.row,1),(.value,0)]⟩],
    fun i => match i.val with
    | 0 => .arrow (.inl 1) .empty (.inl 2) (.var 0)
    | 1 => .arrow (.inr 0) .empty (.inr 0) .empty
    | _ => .base .unit,
    fun p => if p.val = 1 then 0 else 1⟩

def nativeHead500 : GeneralDeclarationPatterns.Pattern := .app 9 [.var 106,.var 108]

def declaration500 : Declaration :=
  ⟨81,7,[.record 20 (.var 14) (.var 8),nativeHead500],[firstClause498,secondClause498],[],[]⟩

def surface500 : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[.row,.type],9⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,2,[]⟩,⟨8,2,[]⟩]⟩,[declaration500]⟩

def rootNative500 : Capture := ⟨200,205,210⟩
def nativeInputRow500 (n : Nat) : Argument Nat := .inr (.point (.var n))
def valueInt500 : TyTerm Nat := .base .int
def valueJoin500 : TyTerm Nat := .union valueInt500 valueInt500

def nativeInputValue500 (lo hi : TyTerm Nat) : Argument Nat :=
  .inl (.interval (.ordinary lo) (.ordinary hi))

def lowerNative500 : Endpoint Nat :=
  .nominal 9 [nativeInputRow500 101,nativeInputValue500 valueInt500 valueJoin500]
def upperNative500 : Endpoint Nat :=
  .nominal 9 [nativeInputRow500 111,nativeInputValue500 valueJoin500 valueInt500]

def nativeLoOrigin500 : Origin := ⟨100,[61,89,70],lowerNative500⟩
def nativeHiOrigin500 : Origin := ⟨110,[61,89,71],upperNative500⟩

def capture500 (n : Nat) : Capture :=
  if n = 14 then ⟨1,4,7⟩ else if n = 8 then ⟨2,5,8⟩ else
    if n = 106 then ⟨107,108,109⟩ else if n = 108 then ⟨104,105,106⟩ else ⟨75,76,77⟩

def nativeAtoms500 : List (Atom Nat) :=
  [.rowLe (.var 101) (.var 107),.rowLe (.var 107) (.var 101),
   .rowLe (.var 111) (.var 109),.rowLe (.var 109) (.var 111),
   .tyLe valueInt500 (.var 104),.tyLe (.var 104) valueInt500,
   .tyLe valueJoin500 (.var 106),.tyLe (.var 106) valueJoin500,
   .tyLe valueJoin500 (.var 104),.tyLe (.var 104) valueJoin500,
   .tyLe valueInt500 (.var 106),.tyLe (.var 106) valueInt500,
   .rowLe (.var 101) (.var 111),
   .tyLe valueInt500 valueJoin500,.tyLe valueInt500 valueInt500,
   .tyLe valueJoin500 valueJoin500,.tyLe valueJoin500 valueInt500]

inductive Perturbation500 where
  | none | issuer | cross | bind

def atomsFor500 : Perturbation500 → List (Atom Nat)
  | .none | .issuer => nativeAtoms500
  | .cross => nativeAtoms500.erase (.tyLe valueJoin500 valueJoin500)
  | .bind => nativeAtoms500.erase (.tyLe (.var 106) valueInt500)

def routesFor500 : Perturbation500 → List Alias
  | .issuer => [⟨200,100,[61,89,79]⟩,⟨210,110,[61,89,71]⟩]
  | _ => [⟨200,100,[61,89,70]⟩,⟨210,110,[61,89,71]⟩]

def ordinary500 (alter : Perturbation500) : GeneralDeclarativeHead320.State :=
  { bothBounds498 with normal := { bothBounds498.normal with ordinary := atomsFor500 alter } }

def buildExample500 (alter : Perturbation500) : Option Problem := do
  let compiled ← compile sourceModes500
  let source ← GeneralSourceMetadataBareBundle291.compile surface500
  let env : Environment := ⟨3,1,1,sourceModes500,compiled,source⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨env,ordinary500 alter,[]⟩,List.replicate 9 [] ++ [layout],
      spanOrigins494 ++ [nativeLoOrigin500,nativeHiOrigin500],routesFor500 alter⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61,89],⟨7,[spanRoots494,rootNative500],[]⟩⟩⟩

private theorem existsExample500 (alter : Perturbation500) : (buildExample500 alter).isSome = true := by
  cases alter <;> decide +kernel

def example500 (alter : Perturbation500) : FullProblem :=
  liftProblem ((buildExample500 alter).get (existsExample500 alter))

def frame500 (alter : Perturbation500) :
    AuthoredBodyFrame393 (example500 alter).old.state.core (example500 alter).old.root := by
  have cell : OriginalRosterCell485 (example500 alter) 0 (0,declaration500) := by
    apply (roster_cell_reads_exactly_its_two_original_slots485 ..).mp
    cases alter <;> decide +kernel
  exact ⟨0,declaration500,cell.2.2,List.mem_of_getElem? cell.1,
    ⟨fun cl i => ⟨100+cl.id+i,200+cl.id+i,300+cl.id+i⟩,fun cl i => 400+cl.id+i⟩,capture500⟩

def site500 (alter : Perturbation500) : G06OriginalSite498 (example500 alter) :=
  (readG06OriginalLocation498 (example500 alter) (frame500 alter) originalSixth498).get
    (by cases alter <;> decide +kernel)

def receipt500 (alter : Perturbation500) : G06ReadFrame498 (example500 alter) :=
  fun data => if data = [8,1,1] then some (site500 alter) else none

private def variableWire500 (n : Nat) : G06ReadWire499 := .capture (.refl n) (.refl n)

def whereList500 : List G06WhereWire499 :=
  [⟨[⟨.interval 4,.interval 5⟩],variableWire500 1,variableWire500 4,variableWire500 7⟩,
   ⟨[⟨.interval 2,.interval 3⟩],variableWire500 2,variableWire500 5,variableWire500 8⟩]

def headList500 : List G06HeadWire499 := [.ordinary (.direct (.particular 2)),.native 3 4 8]

def packet500 : G06FiniteWitness498 :=
  ⟨[8,1,1],encodeG06SourcePacket499 (encodeG06MixedList499 headList500) (encodeG06WhereList499 whereList500)⟩

def run500 (alter : Perturbation500) (released ready : Bool) : Bool :=
  let site := site500 alter
  let r := if ready then G06Report498.ready site.key else G06Report498.delayed site.key
  checkG06ConcreteEnvelope499 (example500 alter) (tripletReportTable496 (if released then [77] else []))
    (receipt500 alter) (fun _ _ => false) (.inr r) (.inr packet500)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
