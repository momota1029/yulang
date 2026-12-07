import Yulang.I143EnvelopeResume681

namespace Yulang.I143.C681.EnvelopeResumeAudit

open Yulang.I143.C680
open C680.FreeAxisFamily (input unitTy row)
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)

def actual : Input 1 := input 31 0 1
def sharesResult : Input 1 := input 31 0 0

#guard (infer actual).residual.isSome
#guard (RepeatedResidual.resume actual).alternatives.isEmpty
#guard EnvelopeResume.check actual
#guard (EnvelopeResume.resume actual).alternatives.length == 1
#guard !(EnvelopeResume.resume actual).residual.isSome
#guard (EnvelopeResume.resume sharesResult).residual.isSome
#guard (EnvelopeResume.resume sharesResult).alternatives.isEmpty

def principalConcrete : Computation :=
  (Common.arrow ConcreteEnvelope.envelopeDomain Common.rowEmpty unitTy (row 31),Common.rowEmpty)

theorem actual_typed_least : Declarative actual principalConcrete :=
  (ConcreteEnvelope.actual_least 31 principalConcrete).mpr (Common.subtype_refl _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 16500000 in
theorem actual_verified_certificate : EnvelopeResume.check actual = true := by cbv

theorem all_actual_results (out : Computation) (typed : Declarative actual out) :
    ∃ a ∈ (EnvelopeResume.resume actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  EnvelopeResume.readback actual actual_verified_certificate out typed

theorem actual_latency_preserved :
    ∃ a ∈ (EnvelopeResume.resume actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) principalConcrete :=
  all_actual_results _ actual_typed_least

private def capture : EnvelopeRewrite.Atom Empty :=
  ⟨.empty,.empty,.base .unit,.top⟩
private def wrongRow : TyTerm (Empty ⊕ Fin 1) :=
  match capture.sides.1 with
  | .arrow domain _ res outgoing => .arrow domain (.var (.inr 0)) res outgoing
  | t => t

theorem row_scope_not_discarded :
    (EnvelopeRewrite.detect wrongRow capture.sides.2).isNone = true := by cbv

theorem unknown_upper_scope_not_erased :
    (EnvelopeRewrite.detect capture.sides.1 (.var (.inr 0))).isNone = true := by cbv

end Yulang.I143.C681.EnvelopeResumeAudit

#print axioms Yulang.I143.C681.ConcreteEnvelope.inner_replace
#print axioms Yulang.I143.C681.ConcreteEnvelope.domain_replace
#print axioms Yulang.I143.C681.ConcreteEnvelope.least
#print axioms Yulang.I143.C681.ConcreteEnvelope.actual_least
#print axioms Yulang.I143.C681.EnvelopeRewrite.Atom.exact
#print axioms Yulang.I143.C681.EnvelopeRewrite.detect_exact
#print axioms Yulang.I143.C681.EnvelopeRewrite.pass_exact
#print axioms Yulang.I143.C681.EnvelopeResume.sound
#print axioms Yulang.I143.C681.EnvelopeResume.pending_exact
#print axioms Yulang.I143.C681.EnvelopeResume.readback
#print axioms Yulang.I143.C681.EnvelopeResume.rejected_sound
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.actual_typed_least
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.actual_verified_certificate
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.all_actual_results
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.actual_latency_preserved
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.row_scope_not_discarded
#print axioms Yulang.I143.C681.EnvelopeResumeAudit.unknown_upper_scope_not_erased
