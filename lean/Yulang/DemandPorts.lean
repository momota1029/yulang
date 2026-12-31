import Yulang.DemandSpineMethod

/-! # Tests at a parametric computation interface

The upper tests on values and effects are independent. In particular
there is no need for a greatest finite row when testing a value.
-/
namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural

inductive Test (ι : Type) (d : Nat) (K : Type) where
  | lo (i : ι) (c : Comp (model d K))
  | value (i : ι) (t : Ty d K)
  | row (i : ι) (r : Directed.Row d K)

variable {d : Nat} {K ι : Type}

def Test.Holds (v : ι → Comp (model d K)) : Test ι d K → Prop
  | .lo i c => Comp.le (model d K) c (v i)
  | .value i t => Subtype (v i).1 t
  | .row i r => RowLe (v i).2 r

end Yulang.Demand.Interface
