import Yulang.GeneralDeclarativeI65I74G07SparseSeedC415Packet513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (lookup)

def oneWayCycleSeed513 : List (Nat × Nat) := [(0,1),(1,2),(2,0)]

def oneWayCycleQuotient513 : DirectedClassTable513 :=
  precontractLiteralDirectedTable513 [0,1,2] oneWayCycleSeed513

theorem a_real_three_cycle_without_literal_opposites_does_not_contract513 :
    actualTwoWaySeedEdges513 oneWayCycleSeed513 = [] ∧
      oneWayCycleQuotient513.classNames.length = 3 ∧
      oneWayCycleQuotient513.classReach.length = 9 ∧
      oneWayCycleQuotient513.read 0 0 = true ∧
      oneWayCycleQuotient513.read 0 2 = true ∧
      oneWayCycleQuotient513.read 3 3 = false := by decide +kernel

def twoClassOneWaySeed513 : List (Nat × Nat) :=
  [(8,10),(10,8),(10,20),(20,21),(21,20),(21,30)]

def twoClassOneWayQuotient513 : DirectedClassTable513 :=
  precontractLiteralDirectedTable513 [8,10,20,21,30,201] twoClassOneWaySeed513

theorem two_separate_literal_components_retain_reach_between_but_not_back513 :
    twoClassOneWayQuotient513.nameToClass.addresses.length = 6 ∧
      twoClassOneWayQuotient513.classNames.length = 4 ∧
      twoClassOneWayQuotient513.classReach.length = 5 ∧
      twoClassOneWayQuotient513.read 8 30 = true ∧
      twoClassOneWayQuotient513.read 20 8 = false ∧
      twoClassOneWayQuotient513.read 8 8 = true ∧
      twoClassOneWayQuotient513.read 20 20 = true ∧
      twoClassOneWayQuotient513.read 30 30 = false ∧
      twoClassOneWayQuotient513.read 201 201 = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
