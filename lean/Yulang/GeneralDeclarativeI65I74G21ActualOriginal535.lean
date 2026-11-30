import Yulang.GeneralDeclarativeI65I74G21MixedFixture535
import Yulang.GeneralDeclarativeI65I74G21AuthoredKindInput535

set_option maxHeartbeats 3000000
namespace Yulang.G21OriginalKind535.Actual
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeI65 (State Request Model Fits Origin visible)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open Fixture (projection row val table complete valueInv)

def original : Declaration := ⟨81,7,[.app 9 [.var 6,.var 10,.var 11,.app 20 []]],[],[],[]⟩
def differentChild : Declaration := {original with id := 82, head := [.app 9 [.var 6,.var 10,.var 11,.app 21 []]]}
def invisible : Declaration := {original with id := 83, role := 8}

def surface : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[.row,.type,.row,.type],9⟩,.unclassified⟩,
    ⟨20,some ⟨[],20⟩,.primitive (.scalar .int)⟩,
    ⟨21,some ⟨[],21⟩,.primitive (.scalar .bool)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[]⟩,⟨8,1,[]⟩]⟩,
    [original,invisible,differentChild]⟩

def env? : Option Environment := do
  let graph ← compile projection
  let book ← GeneralSourceMetadataBareBundle291.compile surface
  pure ⟨3,2,2,projection,graph,book⟩
def env : Environment := env?.get (by decide +kernel)

def left : Endpoint Nat := .nominal 9 [row 5,val 11,row 12,intArgument]
def right : Endpoint Nat := .nominal 9 [row 7,val 14,row 15,intArgument]
def q : Request := ⟨[71],⟨7,[⟨1,3,2⟩],[]⟩⟩
def lo : Origin := ⟨1,q.occurrence,left⟩
def hi : Origin := ⟨2,q.occurrence,right⟩
def s : State := ⟨⟨env,⟨⟨[],[]⟩,[]⟩,[]⟩,table,[lo,hi],[]⟩
def ok : OriginalKindWire := ⟨0,0,0,1⟩
def selected : Site := ⟨3,valueInv⟩
def effect : Common.Row := fun a => a = (56,[1,-2])
def literalModel : Model := ⟨
  fun i => if i = 5 then (.base .int,effect) else (.bottom,Common.rowEmpty),
  fun _ => none,fun i => if i = 1 then some left else if i = 2 then some right else none⟩

theorem real_mixed_input_uses_actual_roster_and_distinct_originals535 :
    visible s q = [original,differentChild] ∧
      checkOriginalKindTape s q ok complete = true ∧ checkOriginalInt s q ok selected = true := by
  decide +kernel

theorem same_parent_and_layout_do_not_authenticate_the_wrong_visible_child535 :
    checkOriginalKindTape s q {ok with candidateOrdinal := 1} complete = true ∧
      checkOriginalInt s q {ok with candidateOrdinal := 1} selected = false ∧
      checkOriginalInt s q {ok with candidateOrdinal := 2} selected = false ∧
      checkOriginalInt s q {ok with lowerOrigin := 1,upperOrigin := 0} selected = false ∧
      checkOriginalInt {s with origins := [lo,{hi with issuer := [72]}]} q ok selected = false := by
  decide +kernel

theorem literal_leaf_receipt_does_not_guess_the_meaning_of_a_variable535 :
    checkOriginalInt {s with origins :=
      [lo,{hi with endpoint := .nominal 9 [row 7,val 14,row 15,val 5]}]} q ok selected = false ∧
    (literalModel.assignment 5).1 = .base .int ∧ (literalModel.assignment 5).2 = effect := by
  exact ⟨by decide +kernel,rfl,rfl⟩

theorem fitted_actual_originals_without_native_center535 :
    Fits s literalModel ∧ literalModel.nativeSyntax 3 = none := by
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,rfl⟩
  · intro _ e; cases e
  · intro _ e; cases e
  · intro _ e; cases e
  · intro _ e; cases e
  · intro a ha
    change a ∈ [lo,hi] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rfl

end Yulang.G21OriginalKind535.Actual
