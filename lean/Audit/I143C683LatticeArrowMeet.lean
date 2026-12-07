import Audit.I143C683Lattice

namespace Yulang.I143.C683.LatticeArrowMeet
open LayoutAudit LatticeAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : LatticeResume.check (actual arrowMeet) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual arrowMeet) out) :
    ∃ a ∈ (LatticeResume.resume (actual arrowMeet)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LatticeResume.readback _ certificate out typed

end Yulang.I143.C683.LatticeArrowMeet

#print axioms Yulang.I143.C683.LatticeArrowMeet.certificate
#print axioms Yulang.I143.C683.LatticeArrowMeet.covers
