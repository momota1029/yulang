import Yulang.GeneralDeclarativeI65I74G13EveryGroup527

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527.Fixture

structure Span527 where
  lower : Nat
  center : Nat
  upper : Nat

def spans527 : List Span527 :=
  [⟨51,11,91⟩,⟨52,21,92⟩,⟨51,12,91⟩,⟨51,13,91⟩,⟨52,22,92⟩,⟨53,61,93⟩,⟨51,11,91⟩]
def binders527 := [7,9,7,7,9,11,7]
def ab527 : CenterReceipt527 := ⟨7,0,2,11,12⟩
def ac527 : CenterReceipt527 := ⟨7,0,3,11,13⟩
def de527 : CenterReceipt527 := ⟨9,1,4,21,22⟩
def groupReceipts527 := [ab527,ac527,de527]
def checkGroup527 := checkOrderedCenterTape527 Span527.center binders527 spans527

theorem the_two_actual_repeating_groups_check_and_no_third_position_can_be_omitted527 :
    checkGroup527 groupReceipts527 = true ∧
    checkGroup527 [ab527,de527] = false ∧
    checkGroup527 [ac527,ab527,de527] = false ∧
    checkGroup527 [ab527,{ac527 with firstCenter := 51,laterCenter := 91},de527] = false ∧
    checkGroup527 [ab527,{ac527 with first := 2,firstCenter := 12},de527] = false ∧
    checkGroup527 (groupReceipts527 ++ [⟨7,0,6,11,11⟩]) = false := by
  decide +kernel

theorem a_fitting_choice_of_endpoints_does_not_make_the_omitted_actual_third_center_agree527 :
    let abstractType : Nat → Nat := fun c => if c = 13 then 1 else 0
    (∀ r ∈ [ab527,de527], abstractType r.laterCenter = abstractType r.firstCenter) ∧
    abstractType 51 = abstractType 91 ∧
    ¬ AllFirstCenterAgreements527 Span527.center binders527 spans527 (fun x y => abstractType x = abstractType y) := by
  dsimp only
  refine ⟨?_,rfl,?_⟩
  · intro r occurs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at occurs
    rcases occurs with rfl|rfl <;> rfl
  · intro agrees
    have falseEq := agrees 7 0 3 ⟨51,11,91⟩ ⟨51,13,91⟩ rfl rfl rfl rfl
    have impossible : (1 : Nat) = 0 := falseEq
    exact Nat.one_ne_zero impossible

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527.Fixture
