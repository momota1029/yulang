import Yulang.DemandDagPolarInputs
import Yulang.DemandDagPolarOutput

/-!
# The two directions at a use site

The same operation signature plays opposite roles at a request and
inside an operation clause. Constrain the direction actually used,
without imposing any condition on unused declarations.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K ι Op : Type}

def DemandSide : Test ι d K → Prop
  | .lo .. => False
  | .value _ t => Polar false t
  | .row .. => True

def Producer : Output ι d K → Prop
  | .known t => Polar true t
  | .slot _ => True
  | .pair x y | .join x y => Producer x ∧ Producer y
  | .tag _ t => Producer t

def PositiveContext (ctx : Locals (Comp (model d K))) : Prop :=
  ∀ c, some c ∈ ctx → Positive c

def Signatures (s : Op → Signature (model d K) K) : Expr Op K (Fin d) → Prop
  | .var _ | .lit _ | .emptyRecord => True
  | .lam x | .fst x | .snd x | .field _ x | .variant _ x | .boundary _ x => Signatures s x
  | .pair x y | .app x y | .letE x y | .record _ x y | .recordDefault _ x y =>
    Signatures s x ∧ Signatures s y
  | .branch g x y => Signatures s g ∧ Signatures s x ∧ Signatures s y
  | .request op x => Polar false (s op).input ∧ Polar true (s op).output ∧ Signatures s x
  | .handler op g x y => Polar true (s op).input ∧ Polar false (s op).output ∧
    Signatures s g ∧ Signatures s x ∧ Signatures s y

end Yulang.Demand.Interface.Dag
