import Yulang.I144LeastPolyCallC692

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
def leastComputation : Computation := pure .bottom

theorem least_below (a : Computation) : Comp.le Common.model leastComputation a :=
  ⟨CommonEffectTypeNormalisation.bottom_subtype _,Common.rowEmpty_le _⟩

theorem creation_at_least (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (cap : Fin k → Computation) :
    (∃ a, witness q v cap a) ↔ witness q v cap leastComputation := by
  constructor
  · rintro ⟨a,h⟩
    exact (specializes_body q v cap leastComputation a (least_below a) h).1
  · exact fun holds => ⟨_,holds⟩

end Yulang.I144.C692
