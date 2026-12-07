import Yulang.I143MultiRigidTrial679
import Yulang.CommonRigidHeadInspection

namespace Yulang.I143.C679.DefaultBoundary
open Common (Ty Subtype Equivalent required record recordDefault exactEmpty)
open CommonEffectUniversalArms (union_le_iff)

private def a : Ty := .base .bool
private def b : Ty := .base .int
private def present : Ty := record 4 a exactEmpty

private theorem belowRequired (x : Ty) : Subtype (record 4 x exactEmpty) (required 4 x) :=
  Common.common_record_mono 4 (Common.subtype_refl _) Common.exactEmpty_below_width

/-- Unlike ordinary records, a varying whole default does not distribute
over the independent joins of its two arguments. A fallback ignored in the
present source must not reappear against the other assignment's absent source. -/
theorem default_joint_join_fails :
    Subtype (.union (recordDefault 4 present b) (recordDefault 4 exactEmpty a)) (required 4 a) ∧
    ¬ Subtype (recordDefault 4 (.union present exactEmpty) (.union b a)) (required 4 a) := by
  constructor
  · exact (union_le_iff _ _ _).mpr
      ⟨Common.subtype_trans (Common.default_present_record 4 a exactEmpty b).1 (belowRequired a),
        Common.subtype_trans (Common.default_exactEmpty 4 a).1 (belowRequired a)⟩
  · intro tooWide
    have hs := ((union_le_iff present exactEmpty (.union present exactEmpty)).mp
      (Common.subtype_refl _)).2
    have hd := ((union_le_iff b a (.union b a)).mp (Common.subtype_refl _)).1
    have wrong : Subtype (record 4 b exactEmpty) (required 4 a) :=
      Common.subtype_trans (Common.default_exactEmpty 4 b).2
        (Common.subtype_trans (Common.common_default_mono 4 hs hd) tooWide)
    have intBool := ((Common.common_record_iff 4 b a exactEmpty Common.emptyRecord).mp wrong).1
    have imp := (CommonRigidHeadInspection.base_iff .int .bool).mp intBool
    cases imp

end Yulang.I143.C679.DefaultBoundary

#print axioms Yulang.I143.C679.DefaultBoundary.default_joint_join_fails
