import Yulang.I143FullySharedResume681

namespace Yulang.I143.C681.FullySharedAudit

open Yulang.I143.C680
open C680.FreeAxisFamily (input unitTy row)
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)

def actual : Input 1 := input 31 0 0
def earlier : Input 1 := input 31 0 1

#guard (infer actual).residual.isSome
#guard (EnvelopeResume.resume actual).residual.isSome
#guard FullySharedResume.check actual
#guard (FullySharedResume.resume actual).alternatives.length == 1
#guard !(FullySharedResume.resume actual).residual.isSome
#guard !(FullySharedResume.check earlier)
#guard (FullySharedResume.resume earlier).alternatives.length == 1

def concreteLeast : Computation :=
  (Common.arrow ConcreteEnvelope.envelopeDomain Common.rowEmpty unitTy (row 31),Common.rowEmpty)

theorem typed_least : Declarative actual concreteLeast :=
  (FullySharedEnvelope.actual_least 31 concreteLeast).mpr (Common.subtype_refl _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 20000000 in
theorem actual_certificate : FullySharedResume.check actual = true := by cbv

theorem all_real_results (out : Computation) (typed : Declarative actual out) :
    ∃ a ∈ (FullySharedResume.resume actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  FullySharedResume.readback actual actual_certificate out typed

theorem latent_row_present :
    ∃ a ∈ (FullySharedResume.resume actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) concreteLeast :=
  all_real_results _ typed_least

private def captured : FullySharedRewrite.Atom 2 Empty :=
  ⟨0,.empty,.empty,.base .unit,.top⟩

private def changesOccurrence : TyTerm (Empty ⊕ Fin 2) :=
  .arrow (.arrow (.arrow (.var (.inr 0)) .empty (.var (.inr 0)) .empty) .empty (.var (.inr 1)) .empty)
    .empty (.base .unit) .empty

theorem no_merging_distinct_binder :
    (FullySharedRewrite.detect changesOccurrence captured.sides.2).isNone = true := by cbv

end Yulang.I143.C681.FullySharedAudit

#print axioms Yulang.I143.C681.FullySharedEnvelope.result_fresh_absorbs
#print axioms Yulang.I143.C681.FullySharedEnvelope.strengthen_result
#print axioms Yulang.I143.C681.FullySharedEnvelope.domain_replace
#print axioms Yulang.I143.C681.FullySharedEnvelope.least
#print axioms Yulang.I143.C681.FullySharedEnvelope.actual_least
#print axioms Yulang.I143.C681.FullySharedRewrite.Atom.exact
#print axioms Yulang.I143.C681.FullySharedRewrite.detect_exact
#print axioms Yulang.I143.C681.FullySharedRewrite.pass_exact
#print axioms Yulang.I143.C681.FullySharedResume.sound
#print axioms Yulang.I143.C681.FullySharedResume.pending_exact
#print axioms Yulang.I143.C681.FullySharedResume.readback
#print axioms Yulang.I143.C681.FullySharedResume.rejected_sound
#print axioms Yulang.I143.C681.FullySharedAudit.typed_least
#print axioms Yulang.I143.C681.FullySharedAudit.actual_certificate
#print axioms Yulang.I143.C681.FullySharedAudit.all_real_results
#print axioms Yulang.I143.C681.FullySharedAudit.latent_row_present
#print axioms Yulang.I143.C681.FullySharedAudit.no_merging_distinct_binder
