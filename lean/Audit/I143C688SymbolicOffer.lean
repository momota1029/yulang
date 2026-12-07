import Yulang.I143SymbolicSendEffect688
import Audit.I143C688FamilyRows

namespace Yulang.I143.C688.SymbolicOfferAudit
open Yulang.I143.C687
open SymbolicSendEffect
open Yulang.I142.C677 (infer)
open Common (Ty)
open Core.PresenceGeneration (TyTerm)

def scheme : SymbolicSend.Scheme 2 := ⟨SymbolicAudit.first,SymbolicSend.body⟩
def int := groundInput scheme (.base .int)
def bool := groundInput scheme (.base .bool)
theorem int_ok : int.Admissible := ⟨rfl,by decide⟩
theorem bool_ok : bool.Admissible := ⟨rfl,by decide⟩
theorem int_cert : DirectReceipt.checked int = true := by cbv
theorem bool_cert : DirectReceipt.checked bool = true := by cbv

#guard [int,bool].all (fun i => (infer i).alternatives.length == 1 && !(infer i).residual.isSome)

theorem actual_int_offer :
    PipelineImage.Image (infer int) (offer scheme (fun _ => .base .int)).numeric :=
  actual_ground_alternative scheme (fun _ => .base .int) (.base .int) rfl int_ok int_cert

theorem actual_bool_offer :
    PipelineImage.Image (infer bool) (offer scheme (fun _ => .base .bool)).numeric :=
  actual_ground_alternative scheme (fun _ => .base .bool) (.base .bool) rfl bool_ok bool_cert

theorem exact_symbolic_offer (a : Ty) :
    SymbolicSend.Judgement SymbolicAudit.authored (fun _ => a)
      (offer scheme (fun _ => a)).numeric := by
  apply (source_model_checked _ scheme SymbolicAudit.accepted _ _).mpr
  exact C679.LetEta.comp_refl _

theorem actual_ground_weakening (e : Fin 2 → Ty) (t : TyTerm Empty)
    (center : t.eval Common.model Empty.elim = e scheme.request.center)
    (ad : (groundInput scheme t).Admissible) (cert : DirectReceipt.checked (groundInput scheme t) = true) :
    ∃ a ∈ (infer (groundInput scheme t)).alternatives, ∃ (r : a.RParameters) (v : a.VParameters),
      (∀ out, Yulang.I142.C677.Declarative (groundInput scheme t) out ↔
        Core.PresenceGeneration.Comp.le Common.model (a.instantiate r v) out) :=
  actual_ground_principal scheme e t center ad cert

end Yulang.I143.C688.SymbolicOfferAudit

#print axioms Yulang.I143.C688.SymbolicSendEffect.one_center
#print axioms Yulang.I143.C688.SymbolicSendEffect.latent_exact
#print axioms Yulang.I143.C688.SymbolicSendEffect.no_immediate
#print axioms Yulang.I143.C688.SymbolicSendEffect.source_model_checked
#print axioms Yulang.I143.C688.SymbolicSendEffect.capture_reindex_with_fresh_locals
#print axioms Yulang.I143.C688.SymbolicSendEffect.projection_declares_exact_result
#print axioms Yulang.I143.C688.SymbolicSendEffect.actual_ground_alternative
#print axioms Yulang.I143.C688.SymbolicSendEffect.actual_ground_principal
#print axioms Yulang.I143.C688.SymbolicOfferAudit.int_cert
#print axioms Yulang.I143.C688.SymbolicOfferAudit.bool_cert
#print axioms Yulang.I143.C688.SymbolicOfferAudit.actual_int_offer
#print axioms Yulang.I143.C688.SymbolicOfferAudit.actual_bool_offer
#print axioms Yulang.I143.C688.SymbolicOfferAudit.exact_symbolic_offer
#print axioms Yulang.I143.C688.SymbolicOfferAudit.actual_ground_weakening
