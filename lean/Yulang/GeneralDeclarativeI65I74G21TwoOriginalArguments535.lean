import Yulang.GeneralDeclarativeI65I74G21Controls535

set_option maxHeartbeats 4000000
namespace Yulang.G21OriginalKind535.ActualPair
open GeneralDeclarativeI65 (State Request visible Origin)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarations (Declaration)

def decl : Declaration := ⟨91,7,
  [.app 9 [.var 6,.var 10,.var 11,.app 20 []],
   .app 9 [.var 16,.var 17,.var 18,.app 21 []]],[],[],[]⟩

def surface : InputBundle :=
  ⟨Actual.surface.declared,Actual.surface.snapshot,⟨0,[⟨7,2,[]⟩]⟩,[decl]⟩

def env? : Option Environment := do
  let graph ← compile Fixture.projection
  let book ← GeneralSourceMetadataBareBundle291.compile surface
  pure ⟨3,2,2,Fixture.projection,graph,book⟩

def env : Environment := env?.get (by decide +kernel)
def q : Request := ⟨[96,71],⟨7,[⟨1,3,2⟩,⟨41,43,42⟩],[]⟩⟩
def declaredOrigins : List Origin :=
  [⟨1,q.occurrence,Actual.left⟩,
   ⟨2,q.occurrence,Actual.right⟩,
   ⟨41,q.occurrence,.nominal 9 [Fixture.row 5,Fixture.val 11,Fixture.row 12,scalarArgument .bool]⟩,
   ⟨42,q.occurrence,.nominal 9 [Fixture.row 7,Fixture.val 14,Fixture.row 15,scalarArgument .bool]⟩]
def s : State := ⟨⟨env,⟨⟨[],[]⟩,[]⟩,[]⟩,Fixture.table,declaredOrigins,[]⟩
def firstCell : InputKindCell := ⟨0,0,1,Fixture.complete⟩
def secondCell : InputKindCell := ⟨1,2,3,Fixture.complete⟩
def twoRows := [firstCell,secondCell]

theorem two_actual_argument_positions_recover_the_correct_distinct_primitives535 :
    visible s q = [decl] ∧
      checkCandidateKindTape s q 0 twoRows = true ∧
      checkOriginalScalar s q (firstCell.wire 0) Actual.selected .int = true ∧
      checkOriginalScalar s q (secondCell.wire 0) Actual.selected .bool = true := by
  decide +kernel

theorem cannot_reuse_or_reorder_whole_arguments_even_at_identical_layout535 :
    checkCandidateKindTape s q 0 [secondCell,firstCell] = false ∧
    checkCandidateKindTape s q 0 [firstCell] = false ∧
    checkCandidateKindTape s q 0 [firstCell,{secondCell with lower := 0,upper := 1}] = false ∧
    checkOriginalScalar s q (firstCell.wire 0) Actual.selected .bool = false ∧
    checkOriginalScalar s q (secondCell.wire 0) Actual.selected .int = false := by
  decide +kernel

end Yulang.G21OriginalKind535.ActualPair
