import Yulang.GeneralDeclarativeI65I74OriginalG03bFiniteReturnSearch566
open Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
open Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
open Yulang.GeneralDeclarativeWitnessDeclaredState357 (point)
set_option maxHeartbeats 6000000

def small566 (edges : List RawEdge565) : FreshAfterGraph565 :=
  ⟨[0,1],edges,[(0,⟨[0],⟨8,[point 0],[]⟩⟩),(1,⟨[1],⟨8,[point 1],[]⟩⟩)]⟩

def before566 : FreshAfterGraph565 := small566 [⟨0,0,.structural 3 0⟩,⟨1,0,.structural 4 0⟩]
def once566 : FreshAfterGraph565 := small566 (⟨0,1,.comparison 0⟩::before566.edges)
def twice566 : FreshAfterGraph565 := small566 (⟨1,0,.comparison 1⟩::once566.edges)

theorem actual_small_finder_phase_reduces566 :
    (findOriginalPositive566 before566 0).isSome = true ∧
    (findOriginalPositive566 before566 1).isSome = false ∧
    (findOriginalPositive566 once566 1).isSome = false ∧
    (findOriginalPositive566 twice566 1).isSome = true ∧
    (findOriginalPositive566 twice566 2).isSome = false := by decide +kernel

#print axioms actual_small_finder_phase_reduces566
