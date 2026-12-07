import Yulang.I143UnsupportedGrammar689
import Yulang.I143UnionPlanResume689

/-! The work-only legacy safeguard and union resumption agree on the
entire model set, not just a proposed candidate. The guarded outcome
and the checked union result remain different return types. -/
namespace Yulang.I143.C689.GuardedUnionBridge
open Yulang.I143.C687
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp extend)
open Yulang.I141.C675 (Resolved)
open BaseUnionCode (Mask)

theorem residual_iff_returned_models (table : List (Yulang.I143.C688.SymbolicCenter.Ref n))
    (t : Resolved 1) (p : FamilyObligations.Plan n) (v : Fin n → Mask)
    (pending : FamilyPlanEntry.infer table t = .pending t p) (z : UnionPlanResume.GroundResult)
    (checked : UnionPlanResume.resume table v (FamilyPlanEntry.infer table t) = some z)
    (f : C681.EnvelopeResume.F 1) (saved : UnsupportedGrammar.run z.core = .deferred f)
    (c : Computation) :
    f.Holds (extend Empty.elim c) ↔ Comp.le Common.model z.minimal c :=
  (UnsupportedGrammar.residual_exact z.core f saved c).trans
    ((UnionPlanResume.returns_principal v table t p pending z checked).2 c)

theorem residual_has_the_returned_minimum (table : List (Yulang.I143.C688.SymbolicCenter.Ref n))
    (t : Resolved 1) (p : FamilyObligations.Plan n) (v : Fin n → Mask)
    (pending : FamilyPlanEntry.infer table t = .pending t p) (z : UnionPlanResume.GroundResult)
    (checked : UnionPlanResume.resume table v (FamilyPlanEntry.infer table t) = some z)
    (f : C681.EnvelopeResume.F 1) (saved : UnsupportedGrammar.run z.core = .deferred f) :
    f.Holds (extend Empty.elim z.minimal) :=
  (residual_iff_returned_models table t p v pending z checked f saved z.minimal).mpr (C679.LetEta.comp_refl _)

end Yulang.I143.C689.GuardedUnionBridge
