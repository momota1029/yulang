import Yulang.I143FixedSend687
import Audit.I143C687StripAndOne

namespace Yulang.I143.C687.FixedSendAudit
open FixedSend
open Common (rowLe)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open C685.ArrowShape (E)
open C679.LetEta (pure comp_refl)
open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative infer)

def integer := input 71 (.base .int)
def boolean := input 81 (.base .bool)
theorem int_adm : integer.Admissible := ⟨rfl,by simp [integer,input,operation]⟩
theorem bool_adm : boolean.Admissible := ⟨rfl,by simp [boolean,input,operation]⟩

#guard [integer,boolean].all (fun p => (infer p).alternatives.length == 1 && !(infer p).residual.isSome)
theorem int_checked : DirectReceipt.checked integer = true := by cbv
theorem bool_checked : DirectReceipt.checked boolean = true := by cbv

theorem principal_at (key : Nat) (A : TyTerm Empty) (ad : (input key A).Admissible)
    (cert : DirectReceipt.checked (input key A) = true) :
    ∃ a ∈ (infer (input key A)).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), ∀ out, Declarative (input key A) out ↔
        Comp.le Common.model (a.instantiate rr vv) out := by
  let T := A.eval Common.model Empty.elim
  have yes := (authored key A (minimum key T)).mpr (comp_refl _)
  obtain ⟨a,mem,rr,vv,eq⟩ := DirectReceipt.readback _ ad cert _ yes
  refine ⟨a,mem,rr,vv,fun c => (authored key A c).trans ?_⟩
  exact ⟨fun h => ⟨Common.subtype_trans eq.1.1 h.1,Common.rowLe_trans eq.2.1 h.2⟩,
    fun h => ⟨Common.subtype_trans eq.1.2 h.1,Common.rowLe_trans eq.2.2 h.2⟩⟩

def Principal (i : Input 1) : Prop :=
  ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
    ∀ out, Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out

theorem int_principal : Principal integer := principal_at 71 (.base .int) int_adm int_checked
theorem bool_principal : Principal boolean := principal_at 81 (.base .bool) bool_adm bool_checked

theorem wrong_center :
    ¬ Declarative boolean (pure (Comp.arrow Common.model (domain (.base .int)) (requested 81 (.base .bool)))) := by
  intro typed
  have req := (authored 81 (.base .bool) _).mp typed
  have cmp := ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp req.1).1
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have yes : ProbeAt rowLe 0 e (Common.observeTy 0 (.base .bool)) (.base .bool) := rfl
  have nope := (producerLeAt_iff_probe _ _ _).mp (cmp 0 0) e (.base .bool) yes
  contradiction

end Yulang.I143.C687.FixedSendAudit

#print axioms Yulang.I143.C687.FixedSend.action_lower
#print axioms Yulang.I143.C687.FixedSend.arm_checks
#print axioms Yulang.I143.C687.FixedSend.exact_body
#print axioms Yulang.I143.C687.FixedSend.semantic_minimum
#print axioms Yulang.I143.C687.FixedSend.authored
#print axioms Yulang.I143.C687.FixedSend.numeric_key_erases_parameter
#print axioms Yulang.I143.C687.FixedSend.collision_not_admissible
#print axioms Yulang.I143.C687.FixedSendAudit.int_checked
#print axioms Yulang.I143.C687.FixedSendAudit.bool_checked
#print axioms Yulang.I143.C687.FixedSendAudit.principal_at
#print axioms Yulang.I143.C687.FixedSendAudit.int_principal
#print axioms Yulang.I143.C687.FixedSendAudit.bool_principal
#print axioms Yulang.I143.C687.FixedSendAudit.wrong_center
