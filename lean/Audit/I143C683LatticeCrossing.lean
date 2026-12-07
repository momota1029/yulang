import Audit.I143C683Lattice

namespace Yulang.I143.C683.LatticeCrossing
open LayoutAudit LatticeAudit
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option cbv.maxSteps 10000000

theorem certificate : LatticeResume.check (actual crossing) = true := by cbv

theorem covers (out : Computation) (typed : Declarative (actual crossing) out) :
    ∃ a ∈ (LatticeResume.resume (actual crossing)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  LatticeResume.readback _ certificate out typed

end Yulang.I143.C683.LatticeCrossing

#print axioms Yulang.I143.C683.LatticeCrossing.certificate
#print axioms Yulang.I143.C683.LatticeCrossing.covers
