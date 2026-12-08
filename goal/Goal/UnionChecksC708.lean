import Goal.MixedFormRuntime
import Goal.BottomRepairChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.UnionChecksC708

abbrev narrow : MonoTy := .union .int (.nominal 4)
abbrev broad : MonoTy := .union .bool (.union (.nominal 4) .int)

theorem old_conservative_check_missed :
    SubtypeWitness.checkAt (GroundCheck.nodeCount narrow+GroundCheck.nodeCount broad) narrow broad = false := rfl

theorem all_cast_rigid_union_inclusion : Subtype narrow broad :=
  RecordDecision.check_sound _ _ rfl

theorem missing_head_is_genuinely_outside : ¬ Subtype (.nominal 5) broad := by
  intro low
  have yes := (RecordDecision.check_exact (.nominal 5) broad rfl).mpr low
  change some false = some true at yes
  cases yes

theorem rigid_union_inside_arrow_result :
    Subtype (.arrow .bool narrow) (.arrow .bool broad) :=
  RecordDecision.check_sound _ _ rfl

theorem structurally_mixed_union_now_reduces_to_top :
    RecordDecision.check .bool (.union .bool (.record .nil)) = some true := rfl

#guard SubtypeWitness.check narrow broad
#guard !SubtypeWitness.check (.nominal 5) broad
#guard SubtypeWitness.check (.arrow .bool narrow) (.arrow .bool broad)
#guard SubtypeWitness.check (.record (.cons 2 narrow .nil)) (.record (.cons 2 broad .nil))

end Yulang.Goal.UnionChecksC708
