import Yulang.GeneralDeclarativeI65I74OriginalWherePacket496

/-! A small original source fixture shared by independent C497 audits.
It is not imported by the executable roster or by its proofs. -/
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Fixture497
open GeneralDeclarativeI65 (Origin B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open Checker408 (Problem)
open RetainedFull445 (liftProblem FullProblem)

def bodies : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def original : Declaration := ⟨57,7,[openHead 20 9 8],[tailRequirement 7 8 66],[],[]⟩
def decoy : Declaration := ⟨58,7,[openHead 20 9 8],[],[],[]⟩
def offRole : Declaration := {original with id := 201, role := 11}
def sibling : Declaration := ⟨202,7,[openHead 20 9 13],[tailRequirement 7 13 71],[],[]⟩

def surface (rows : List Declaration) : InputBundle :=
  let prims : List Row := [⟨9,some ⟨[],9⟩,.primitive (.scalar .int)⟩]
  ⟨⟨.absent,prims⟩,⟨.absent,prims⟩,⟨0,[⟨7,1,[]⟩]⟩,rows⟩

def sourceBuild (rows : List Declaration) (ordinary : GeneralDeclarativeHead320.State)
    (origins : List Origin) (path : List Nat) (root : Capture) : Option Problem := do
  let program ← compile bodies
  let source ← GeneralSourceMetadataBareBundle291.compile (surface rows)
  let environment : Environment := ⟨0,0,0,bodies,program,source⟩
  let s : GeneralDeclarativeI65.State := ⟨⟨environment,ordinary,[]⟩,[],origins,[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨path,⟨7,[root],[]⟩⟩⟩

def pointOrigins : List Origin := [⟨0,[22],openTerm 20 1 2⟩]
def pointRaw (value : Expr := .primitive (.scalar .int) []) : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[openRow 0 20 1 2,⟨1,value⟩]⟩
def buildPoint (value : Expr := .primitive (.scalar .int) []) : Option Problem :=
  sourceBuild [original] (pointRaw value) pointOrigins [61] ⟨0,0,0⟩
def strProblem : FullProblem := liftProblem ((buildPoint (.primitive (.scalar .str) [])).get rfl)
def pairPayload : Expr := .primitive .pair [.primitive (.scalar .int) [],.primitive (.scalar .str) []]
def pairProblem : FullProblem := liftProblem ((buildPoint pairPayload).get rfl)
def wrongArityPayload : Expr := .primitive (.scalar .str) [.variable 91]
def wrongArityProblem : FullProblem := liftProblem ((buildPoint wrongArityPayload).get rfl)
def pointTable (value : Expr) (owners : List Nat) : Table := ⟨[],[(⟨1,value⟩,77)],owners⟩

def spanRoots : Capture := ⟨0,3,6⟩
def spanClaim : RawWhereSpan494 := ⟨spanRoots,20,⟨1,4,7⟩,⟨2,5,8⟩,⟨0,1,2⟩⟩
def spanOrigins : List Origin :=
  [⟨0,[22],openTerm 20 1 2⟩,⟨3,[39],openTerm 20 4 5⟩,⟨6,[64],openTerm 20 7 8⟩]
def spanCenter : Equation := ⟨5,.primitive .emptyRecord []⟩
def spanUpper : Equation := ⟨8,.primitive .emptyRecord []⟩
def spanRows : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[(0,3),(3,6),(2,5),(5,8)]⟩,
   [openRow 0 20 1 2,intRow 1,openRow 3 20 4 5,intRow 4,
    openRow 6 20 7 8,intRow 7,spanUpper,spanCenter]⟩
def lowerAlias : Equation := ⟨9,.variable 2⟩
def lowerValue : Equation := ⟨9,.record 99 (.primitive (.scalar .int) []) (.primitive .emptyRecord [])⟩
def tripletRows : GeneralDeclarativeHead320.State :=
  {spanRows with equations := spanRows.equations ++ [lowerAlias,lowerValue]}
def tripletTable (owners : List Nat) (centerAvailable : Bool := true) : Table :=
  ⟨(if centerAvailable then [intRow 4] else []) ++ [lowerValue,spanUpper,spanCenter],
    [(lowerAlias,77)],owners⟩
def buildSpan (rows : GeneralDeclarativeHead320.State := spanRows)
    (origins : List Origin := spanOrigins) (decls : List Declaration := [decoy,original]) :
    Option Problem := sourceBuild decls rows origins [61,89] spanRoots
def observedSpan : Problem := (buildSpan).get rfl
def transitiveRows : GeneralDeclarativeHead320.State :=
  {spanRows with normal := ⟨[.tyLe (.var 2) (.var 91)],[(0,3),(3,6),(91,5),(5,8)]⟩}
def transitiveSpan : Problem := (buildSpan transitiveRows).get rfl
def rawCycleRows : GeneralDeclarativeHead320.State :=
  {spanRows with equations := spanRows.equations ++ [⟨0,.variant 55 (.variable 0)⟩]}
def rawCycleProblem : FullProblem := liftProblem ((buildSpan rawCycleRows).get rfl)
def literalDigest : OriginalWhereDigest496 := ⟨1,66,[61,89,0],2,5,8⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Fixture497
