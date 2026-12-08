import Yulang.I144PolyEntryC692

/-! A lambda still has to be typable when its variable is unused. The
fresh argument used to prove existence of *some* RHS typing can be
chosen bottom. It does not replace the fresh argument at each use. -/
namespace Yulang.I144.C692
open C691
open C691.GeneralizedCapture (witness)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I141.C675 (Resolved)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure)

variable {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}
theorem generalized_test_equiv (q : OpenBody.Packet table (k+1) e)
    (b : PolyBody.Code n (k+1)) (v : Fin n → Common.Ty) (cap : Fin k → Computation) :
    (PolyLet.Code.generalized q.code b).Holds v cap ↔ witness q v cap leastComputation ∧
      b.Holds q.code v cap (PolyLet.useEnvironment cap) :=
  and_congr (creation_at_least q v cap) Iff.rfl

end Yulang.I144.C692
