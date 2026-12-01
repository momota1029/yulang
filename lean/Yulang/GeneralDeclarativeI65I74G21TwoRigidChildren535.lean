import Yulang.GeneralDeclarativeI65I74G21AllRawSlots535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Yulang.G21OriginalKind535.TwoRigid
open GeneralDeclarativeI65 (State Request Origin)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile lookup)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarations (Declaration)
open CommonDeclaredNominalInspection (Parameter Registry)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeGraphRows321 (structural literal_head)
open GeneralDeclarativeInspect321 (Visit)

def valueCov : Parameter := ⟨.value,.covariant⟩
def layout := [Fixture.rowCov,Fixture.valueInv,valueCov]

def projection : Source 4 2 1 :=
  ⟨[⟨30,[(.row,2),(.value,0),(.value,1)]⟩],
    fun i => match i.val with
    | 0 => .arrow (.inl 1) .empty (.inl 2) (.var 0)
    | 1 => .arrow (.inr 0) .empty (.inr 0) .empty
    | 2 => .base .unit
    | _ => .parameter 1,
    fun p => if p.val = 1 then 3 else 0⟩

def decl : Declaration := ⟨97,7,[.app 30 [.var 5,.app 20 [],.app 21 []]],[],[],[]⟩

def surface : InputBundle :=
  let rows : List Row := [⟨30,some ⟨[.row,.type,.type],30⟩,.unclassified⟩,
    ⟨20,some ⟨[],20⟩,.primitive (.scalar .int)⟩,
    ⟨21,some ⟨[],21⟩,.primitive (.scalar .bool)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[]⟩]⟩,[decl]⟩

def env? : Option Environment := do
  let graph ← compile projection
  let book ← GeneralSourceMetadataBareBundle291.compile surface
  pure ⟨4,2,1,projection,graph,book⟩
def env : Environment := env?.get (by decide +kernel)

def table : Registry := List.replicate 30 [] ++ [layout]
def q : Request := ⟨[86],⟨7,[⟨1,3,2⟩],[]⟩⟩
def point (r : Nat) (a b : Inference.Base) : Endpoint Nat :=
  .nominal 30 [Fixture.row r,scalarArgument a,scalarArgument b]

def nativeLeft : Origin := ⟨1,q.occurrence,point 5 .int .bool⟩
def nativeRight : Origin := ⟨2,q.occurrence,point 7 .int .bool⟩
def wire : OriginalKindWire := ⟨0,0,0,1⟩
def tape : List Site := [⟨0,Fixture.rowCov⟩,⟨1,Fixture.valueInv⟩,⟨2,valueCov⟩]

def rawParent : Equation := ⟨1,.nominal 30 [.variable 5,.variable 15,.variable 16]⟩
def rawInt : Equation := ⟨15,.primitive (.scalar .int) []⟩
def rawBool : Equation := ⟨16,.primitive (.scalar .bool) []⟩
def s : State := ⟨⟨env,⟨⟨[],[]⟩,[rawParent,rawInt,rawBool]⟩,[]⟩,table,[nativeLeft,nativeRight],[]⟩
def swapped : State := {s with origins := [
  {nativeLeft with endpoint := point 5 .bool .int},nativeRight]}
def projected : Expr := .nominal 30 [.variable 5,.primitive (.scalar .int) [],.primitive (.scalar .bool) []]

theorem both_real_rigid_children_are_projected_at_their_own_slots535 :
    ((compile projection).bind fun g => lookup g 30) = some layout ∧
      checkOriginalKindTape s q wire tape = true ∧
      checkOriginalScalar s q wire ⟨1,Fixture.valueInv⟩ .int = true ∧
      checkOriginalScalar s q wire ⟨2,valueCov⟩ .bool = true ∧
      projectOriginalMixedHead s q wire tape = some projected := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩

theorem swapping_same_kind_literal_children_keeps_layout_but_not_matching535 :
    checkOriginalKindTape swapped q wire tape = true ∧
      projectOriginalMixedHead swapped q wire tape = none := ⟨by decide +kernel,rfl⟩

private theorem actualParent : structural s.current.ordinary 1 (.nominal 30 [5,15,16]) :=
  literal_head (s := s.current.ordinary) (exp := .nominal 30 [.variable 5,.variable 15,.variable 16])
    (show rawParent ∈ s.current.ordinary.equations from List.mem_cons_self) rfl

theorem exact_projection_reaches_both_real_raw_children535 :
    Visit (structural s.current.ordinary) 1 projected 15 ∧
      Visit (structural s.current.ordinary) 1 projected 16 :=
  ⟨.nominal (i := 1) actualParent rfl rfl (.here .primitive),
   .nominal (i := 2) actualParent rfl rfl (.here .primitive)⟩

end Yulang.G21OriginalKind535.TwoRigid
