import Yulang.DemandDagBudget

/-!
# Direction of a structural comparison

This sufficient grammar tracks the sign of each occurrence through
arrows. A union may only occur at a producer, an intersection at a
consumer. It constrains the syntax of the comparison. It says nothing
about whether every source elaborator or substitution respects it.
-/
namespace Yulang.Demand.Interface.Dag

open SignedStructural

variable {d : Nat} {K : Type}

def Polar (positive : Bool) : Ty d K → Prop
  | .union p q => positive = true ∧ Polar positive p ∧ Polar positive q
  | .inter p q => positive = false ∧ Polar positive p ∧ Polar positive q
  | .pair p q | .record _ p q => Polar positive p ∧ Polar positive q
  | .variant _ t => Polar positive t
  | .arrow p _ q _ => Polar (!positive) p ∧ Polar positive q
  | _ => True

end Yulang.Demand.Interface.Dag
