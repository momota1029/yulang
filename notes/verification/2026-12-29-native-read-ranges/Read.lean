import Yulang.RegisterLoops

namespace RangeInput

def lookup (first : Int) (n i : Nat) : Option Int :=
  if i < n then some (first + i) else none

theorem indexed (first : Int) (n i : Nat) :
    lookup first n i = ((List.range n).map (fun j : Nat => first + j))[i]? := by
  by_cases h : i < n <;> simp [lookup, h]

theorem fits (first low high z : Int) (n i : Nat)
    (lo : low ≤ first) (hi : first + (n : Int) - 1 ≤ high)
    (success : lookup first n i = some z) : low ≤ z ∧ z ≤ high := by
  unfold lookup at success
  split at success <;> simp at success
  omega

#print axioms indexed
#print axioms fits
end RangeInput
