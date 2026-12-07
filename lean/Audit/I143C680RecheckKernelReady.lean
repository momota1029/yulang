import Yulang.I143RecheckReject680
import Yulang.I143AxisFamily680

namespace Yulang.I143.C680.RecheckKernelReady
open Yulang.I143.C679
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise normalise_exact)
open Core.PresenceGeneration (extend)
open SymbolicResume (certificate dense finish_members)
open AnnotatedFamily (ar boolTy)
open LetEta (comp_refl)

def actual : Input 1 := AxisFamily.input 31 (ar .bottom .top) .bottom [71]

def ready (i : Input s) : Bool :=
  match normalise (RecheckReject.prepare i) with
  | none => false
  | some cs => certificate cs

attribute [local irreducible] RecheckReject.prepare

private theorem exact_for_retry (i : Input s) (valid : ready i = true) (out : Computation)
    (typed : Declarative i out) :
    ∃ a ∈ (RecheckReject.retry i).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  unfold ready at valid
  split at valid
  · contradiction
  · rename_i cs normal
    have hold : (RecheckReject.prepare i).Holds (extend Empty.elim out) :=
      (RecheckReject.prepare_exact i out).mpr typed
    have normalHold := (normalise_exact (RecheckReject.prepare i) cs normal (extend Empty.elim out)).mpr hold
    obtain ⟨c,member,model⟩ := normalHold
    have found : DenseClauses.compact c ∈ dense cs := List.mem_map.mpr ⟨c,member,rfl⟩
    obtain ⟨a,asked,rows,values,equal⟩ := CertifiedRigid.checked_readback _
      (List.all_eq_true.mp valid _ found) out ((DenseClauses.compact_exact _ _).mpr model)
    refine ⟨a,?_,rows,values,equal⟩
    simp only [RecheckReject.retry,normal,valid,↓reduceIte,finish_members]
    exact List.mem_flatMap.mpr ⟨_,found,asked⟩

attribute [local semireducible] RecheckReject.prepare

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 15000000 in
theorem kernel_certificate : ready actual = true := by cbv

theorem kernel_readback_of_retry (out : Computation) (typed : Declarative actual out) :
    ∃ a ∈ (RecheckReject.retry actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  exact_for_retry actual kernel_certificate out typed

private def actualType : Computation :=
  (boolTy,(AnnotatedFamily.seen (s := 1) (ar .bottom .top) .bottom [71]).2)

private theorem actual_typed : Declarative actual actualType :=
  (AxisFamily.family_exact 31 (ar .bottom .top) .bottom [71] _).mpr
    ⟨Common.subtype_refl _,Common.subtype_refl _,comp_refl _⟩

theorem result_with_immediate_row :
    ∃ a ∈ (RecheckReject.retry actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) actualType :=
  kernel_readback_of_retry _ actual_typed

theorem main_entry_of_observed_rejection (prior : RecheckReject.ancestor actual = .rejected)
    (out : Computation) (typed : Declarative actual out) :
    ∃ a ∈ (RecheckReject.resume actual).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  have route : RecheckReject.resume actual = RecheckReject.retry actual := by
    rw [RecheckReject.resume,prior]
  rw [route]
  exact kernel_readback_of_retry out typed

end Yulang.I143.C680.RecheckKernelReady

#print axioms Yulang.I143.C680.RecheckKernelReady.kernel_certificate
#print axioms Yulang.I143.C680.RecheckKernelReady.kernel_readback_of_retry
#print axioms Yulang.I143.C680.RecheckKernelReady.result_with_immediate_row
#print axioms Yulang.I143.C680.RecheckKernelReady.main_entry_of_observed_rejection
