import Yulang.I143FamilyFrame689
import Audit.I143C689Rename

namespace Yulang.I143.C689.FrameAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (A expected)
open FamilyFrame

def ambient : Fin 2 → Common.Ty := fun _ => .base .int

theorem kept_at_both_uses (value1 value2 : Common.Ty) :
    (principalFor [0] (OuterSymbolic.exported expected)).ty ambient value1 =
      (principalFor [0] (OuterSymbolic.exported expected)).ty ambient value2 := rfl

theorem fresh_has_two_instances :
    ∃ u v, Extends [1] ambient u ∧ Extends [1] ambient v ∧
      u A.center = .base .int ∧ v A.center = .base .bool :=
  substitutions_independent [1] ambient A (by decide) _ _

theorem frozen_cannot_pick_bool :
    ¬ ∃ v, Extends [0] ambient v ∧ v A.center = .base .bool := by
  rintro ⟨v,h,value⟩
  have fix := h (0 : Fin 2) (by decide)
  change v 0 = .base .bool at value
  rw [value] at fix
  change (CommonSyntax.Layer.base .bool : Common.Ty) = .base .int at fix
  injection fix with layer
  contradiction

end Yulang.I143.C689.FrameAudit
#print axioms Yulang.I143.C689.FamilyFrame.select_ref
#print axioms Yulang.I143.C689.FamilyFrame.capture_unchanged
#print axioms Yulang.I143.C689.FamilyFrame.representatives_exact
#print axioms Yulang.I143.C689.FamilyFrame.substitutions_independent
#print axioms Yulang.I143.C689.FamilyFrame.captured_equal_in_two_uses
#print axioms Yulang.I143.C689.FamilyFrame.models_of_captured_scheme
#print axioms Yulang.I143.C689.FrameAudit.kept_at_both_uses
#print axioms Yulang.I143.C689.FrameAudit.fresh_has_two_instances
#print axioms Yulang.I143.C689.FrameAudit.frozen_cannot_pick_bool
