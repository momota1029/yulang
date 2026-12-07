import Yulang.I143OneWeakening687
import Audit.I143C687LiteralReject

namespace Yulang.I143.C687.StripAndOneAudit
open Yulang.I142.C677 (External Input Declarative infer)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open C679.LetEta (pure)
open Common (rowLe rowEmpty)

def sample : External := ⟨.base .unit,[SharedStrip.key,SharedStrip.key+1]⟩
def left := SharedStrip.plain sample
def right := SharedStrip.repeated sample

#guard (infer left).alternatives.length == 1 && !(infer left).residual.isSome
#guard (infer right).alternatives.length == 1 && !(infer right).residual.isSome
#guard (infer OneWeakening.input).alternatives.length == 1 && !(infer OneWeakening.input).residual.isSome

theorem left_adm : left.Admissible := ⟨rfl,by simp [left,SharedStrip.plain,SharedStrip.declaration]⟩
theorem right_adm : right.Admissible := ⟨rfl,by simp [right,SharedStrip.repeated,SharedStrip.declaration]⟩
theorem left_checked : DirectReceipt.checked left = true := by cbv
theorem right_checked : DirectReceipt.checked right = true := by cbv
theorem one_checked : DirectReceipt.checked OneWeakening.input = true := by cbv

def images (i : Input s) (x : Computation) : Prop :=
  ∃ a ∈ (infer i).alternatives,
    ∃ (rr : a.RParameters) (vv : a.VParameters), Common.CompEquivalent (a.instantiate rr vv) x

theorem images_equiv (out : Computation) : images left out ↔ images right out := by
  constructor
  · rintro ⟨a,m,r,v,eq⟩
    have known := Yulang.I142.C677.resolved_recursive_core_sound142 _ left left_adm a m r v
    have order := (SharedStrip.strip_least (sample.eval 1) _).mp known
    have goal := (SharedStrip.both_least (sample.eval 1) out).mpr
      ⟨Common.subtype_trans order.1 eq.1.1,Common.rowLe_trans order.2 eq.2.1⟩
    exact DirectReceipt.readback right right_adm right_checked out goal
  · rintro ⟨a,m,r,v,eq⟩
    have known := Yulang.I142.C677.resolved_recursive_core_sound142 _ right right_adm a m r v
    have order := (SharedStrip.both_least (sample.eval 1) _).mp known
    have goal := (SharedStrip.strip_least (sample.eval 1) out).mpr
      ⟨Common.subtype_trans order.1 eq.1.1,Common.rowLe_trans order.2 eq.2.1⟩
    exact DirectReceipt.readback left left_adm left_checked out goal

def handled : Common.Occurrence := (SharedStrip.key,[0])
def protectedHead : Common.Occurrence := (SharedStrip.key,[1])
def sampleRow : Common.Row := fun p => p = handled ∨ p = protectedHead

theorem permission_controls :
    ¬ CommonSignedRows.commonResidual [SharedStrip.key] sampleRow handled ∧
      CommonSignedRows.commonResidual [SharedStrip.key] sampleRow protectedHead := by
  constructor
  · rintro ⟨_,h⟩
    exact h ⟨List.mem_cons_self,fun n yes => (List.mem_singleton.mp yes)⟩
  · refine ⟨Or.inr rfl,fun h => ?_⟩
    exact (by decide : (1:Int) ≠ 0) (h.2 1 List.mem_cons_self)

theorem one_returned_principal :
    ∃ a ∈ (infer OneWeakening.input).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), ∀ out, Declarative OneWeakening.input out ↔
        Comp.le Common.model (a.instantiate rr vv) out :=
  OneWeakening.principal_instance one_checked

theorem one_extra_readback :
    images OneWeakening.input (OneWeakening.least.1,C680.FreeAxisFamily.row SharedStrip.key) :=
  OneWeakening.infer_covers one_checked _

end Yulang.I143.C687.StripAndOneAudit

#print axioms Yulang.I143.C687.SharedStrip.branch_same
#print axioms Yulang.I143.C687.SharedStrip.handler_minimum
#print axioms Yulang.I143.C687.SharedStrip.authored_models
#print axioms Yulang.I143.C687.SharedStrip.generated_models
#print axioms Yulang.I143.C687.SharedStrip.deferred_models
#print axioms Yulang.I143.C687.StripCondition.branch_minimum
#print axioms Yulang.I143.C687.StripCondition.effectful_condition_separates
#print axioms Yulang.I143.C687.DirectReceipt.second_members
#print axioms Yulang.I143.C687.DirectReceipt.readback
#print axioms Yulang.I143.C687.OneWeakening.exact_principal
#print axioms Yulang.I143.C687.OneWeakening.any_immediate
#print axioms Yulang.I143.C687.OneWeakening.principal_instance
#print axioms Yulang.I143.C687.StripAndOneAudit.images_equiv
#print axioms Yulang.I143.C687.StripAndOneAudit.permission_controls
#print axioms Yulang.I143.C687.StripAndOneAudit.one_returned_principal
#print axioms Yulang.I143.C687.StripAndOneAudit.one_extra_readback
