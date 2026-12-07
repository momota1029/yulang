import Audit.I143C683Lattice

namespace Yulang.I143.C683.LatticeMixedMeet
open LayoutAudit LatticeAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : LatticeResume.check (actual mixedMeet) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual mixedMeet) out) :
    ∃ a ∈ (LatticeResume.resume (actual mixedMeet)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LatticeResume.readback _ certificate out typed

end Yulang.I143.C683.LatticeMixedMeet

#print axioms Yulang.I143.C683.LatticeMixedMeet.certificate
#print axioms Yulang.I143.C683.LatticeMixedMeet.covers
