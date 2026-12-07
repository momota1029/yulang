import Yulang.I143IndexedGroundSend688
import Yulang.I143SymbolicSendEffect688

/-! Elaborate one confirmed symbolic source recipe into a finite grounded
table and its actual resolved request/handler indices. Source references
are read from the receipt; unrelated ambient references may change indices
but cannot change the least computation returned by the declared fragment.
This does not infer the valuation from symbolic constraints. -/
namespace Yulang.I143.C688.SymbolicGroundLink
open Yulang.I143.C687
open SymbolicCenter (Ref)
open SymbolicSend (Source Scheme compile)
open FiniteGroundFamilies (groundInput specialise value)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative infer)
open Core.PresenceGeneration (Comp)

def menu (s : Source n) (outer : List (Ref n)) : List (Ref n) :=
  outer ++ [s.request,s.handler]

def project (s : Source n) (outer : List (Ref n)) (v : Fin n → Yulang.Inference.Base) : Option (Input 1) :=
  (compile s).map fun receipt => groundInput v (menu s outer) receipt.request

def minimum (k : Scheme n) (v : Fin n → Yulang.Inference.Base) : Computation :=
  FixedSend.minimum (specialise v k.request).key (value v k.request.center)

theorem lookup_references_present (s : Source n) (k : Scheme n) (h : compile s = some k)
    (other : List (Ref n)) : k.request ∈ menu s other := by
  rw [(SymbolicSend.receipt_derived s k h).2.1]
  exact List.mem_append_right _ List.mem_cons_self

theorem project_shape (s : Source n) (k : Scheme n) (h : compile s = some k)
    (other : List (Ref n)) (v : Fin n → Yulang.Inference.Base) :
    project s other v = some (groundInput v (menu s other) k.request) := by
  simp [project,h]

theorem model_of_projected (s : Source n) (k : Scheme n) (h : compile s = some k)
    (other : List (Ref n)) (v : Fin n → Yulang.Inference.Base) (i : Input 1)
    (real : project s other v = some i) (out : Computation) :
    Declarative i out ↔ Comp.le Common.model (minimum k v) out := by
  have eq := Option.some.inj ((project_shape s k h other v).symm.trans real)
  subst i
  exact IndexedGroundSend.closed_input_exact v (menu s other) k.request
    (lookup_references_present s k h other) out

theorem declare_independent_of_outer_order (s : Source n) (k : Scheme n) (h : compile s = some k)
    (first second : List (Ref n)) (v : Fin n → Yulang.Inference.Base)
    (a b : Input 1) (aa : project s first v = some a) (bb : project s second v = some b) (out : Computation) :
    Declarative a out ↔ Declarative b out :=
  (model_of_projected s k h first v a aa out).trans (model_of_projected s k h second v b bb out).symm

theorem actual_projected_alternative (s : Source n) (k : Scheme n) (h : compile s = some k)
    (other : List (Ref n)) (v : Fin n → Yulang.Inference.Base) (i : Input 1)
    (real : project s other v = some i) (cert : DirectReceipt.checked i = true) :
    PipelineImage.Image (infer i) (minimum k v) := by
  have eq := Option.some.inj ((project_shape s k h other v).symm.trans real)
  subst i
  exact IndexedGroundSend.actual_alternative v (menu s other) k.request
    (lookup_references_present s k h other) cert

theorem actual_projected_principal (s : Source n) (k : Scheme n) (h : compile s = some k)
    (other : List (Ref n)) (v : Fin n → Yulang.Inference.Base) (i : Input 1)
    (real : project s other v = some i) (cert : DirectReceipt.checked i = true) :
    ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      ∀ out, Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out := by
  obtain ⟨a,mem,rr,vv,eq⟩ := actual_projected_alternative s k h other v i real cert
  refine ⟨a,mem,rr,vv,fun out => (model_of_projected s k h other v i real out).trans ?_⟩
  exact ⟨fun f => Subsumption.comp_trans ⟨eq.1.1,eq.2.1⟩ f,
    fun f => Subsumption.comp_trans ⟨eq.1.2,eq.2.2⟩ f⟩

end Yulang.I143.C688.SymbolicGroundLink
