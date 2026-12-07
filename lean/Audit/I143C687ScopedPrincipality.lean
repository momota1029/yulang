import Yulang.I143ScopedPrincipality687
import Audit.I143C687PipelineImage
import Audit.I143C687FixedSendAudit

namespace Yulang.I143.C687.ScopedPrincipalityAudit
open ScopedPrincipality
open PipelineImage
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative Input)
open Core.PresenceGeneration (Comp TyTerm)

theorem checked_direct (i : Input s) (h : DirectReceipt.checked i = true) : covered i = true :=
  by simp only [covered,CheckedImage.covered,h,Bool.true_or]

theorem principal_of_least (i : Input s) (ad : i.Admissible) (cert : covered i = true)
    (minimum : Computation) (lower : ∀ out, Declarative i out ↔ Comp.le Common.model minimum out) :
    Principal i (run i) := by
  obtain ⟨a,mem,_,_,_,type⟩ := least_extracted i ad cert minimum lower
  exact ⟨a,mem,type⟩

theorem echo_principal : Principal EchoApply.input (run EchoApply.input) :=
  principal_of_least EchoApply.input EchoApply.close_admissible PipelineImageAudit.echo_covered
    EchoApply.minimum EchoApply.declarative_exact

theorem pure_arrow_principal : Principal OneWeakening.input (run OneWeakening.input) :=
  principal_of_least OneWeakening.input OneWeakening.admissible
    (checked_direct _ StripAndOneAudit.one_checked) OneWeakening.least OneWeakening.exact_principal

theorem fixed_send_principal (key : Nat) (A : TyTerm Empty) (ad : (FixedSend.input key A).Admissible)
    (cert : DirectReceipt.checked (FixedSend.input key A) = true) :
    Principal (FixedSend.input key A) (run (FixedSend.input key A)) :=
  principal_of_least _ ad (checked_direct _ cert) _ (FixedSend.authored key A)

theorem fixed_send_integer : Principal FixedSendAudit.integer (run FixedSendAudit.integer) :=
  fixed_send_principal 71 (.base .int) FixedSendAudit.int_adm FixedSendAudit.int_checked

theorem fixed_send_boolean : Principal FixedSendAudit.boolean (run FixedSendAudit.boolean) :=
  fixed_send_principal 81 (.base .bool) FixedSendAudit.bool_adm FixedSendAudit.bool_checked

end Yulang.I143.C687.ScopedPrincipalityAudit

#print axioms Yulang.I143.C687.ScopedPrincipality.up_mono
#print axioms Yulang.I143.C687.ScopedPrincipality.criterion
#print axioms Yulang.I143.C687.ScopedPrincipality.singleton
#print axioms Yulang.I143.C687.ScopedPrincipality.least_extracted
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.principal_of_least
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.echo_principal
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.pure_arrow_principal
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.fixed_send_principal
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.fixed_send_integer
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.fixed_send_boolean
