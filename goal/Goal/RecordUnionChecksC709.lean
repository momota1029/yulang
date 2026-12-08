import Goal.ArrowUnionChecksC709

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordUnionChecksC709

def left : RecordTy Empty .producer :=
  .cons 7 .int (.cons 7 .unit (.cons 2 .unit .nil))
def right : RecordTy Empty .producer :=
  .cons 3 .unit (.cons 7 .bool (.cons 7 .unit .nil))

def joined : MonoTy := .union (.record left) (.record right)
def visible : MonoTy := .record (.cons 7 .int .nil)
def privateLeft : MonoTy := .record (.cons 2 .unit .nil)
def incorrectlySecond : MonoTy := .record (.cons 7 .unit .nil)

theorem retains_first_common_and_drops_private_labels :
    CastExtension.fieldAt (RecordUnion.common right left) 7 = some (.union .int .bool) ∧
    CastExtension.fieldAt (RecordUnion.common right left) 2 = none ∧
    CastExtension.fieldAt (RecordUnion.common right left) 3 = none :=
  ⟨rfl,rfl,rfl⟩

theorem recognises_a_shared_field_of_a_union :
    RecordDecision.check visible joined = some true ∧ Subtype visible joined := by
  exact ⟨rfl,RecordDecision.check_sound _ _ rfl⟩

theorem hidden_duplicate_is_not_a_valid_result :
    RecordDecision.check incorrectlySecond joined = some false ∧ ¬Subtype incorrectlySecond joined := by
  refine ⟨rfl,?_⟩
  intro wrong
  have refuses := (RecordDecision.check_exact _ _ rfl).mpr wrong
  cases refuses

#guard RecordDecision.check privateLeft joined == some false
#guard RecordDecision.check
  (.record (.cons 0 visible .nil))
  (.record (.cons 0 joined .nil)) == some true

def closedMixed : MonoTy := .union .int (.record (.cons 3 .bool .nil))

theorem disjoint_producer_shapes_are_exactly_top :
    RecordDecision.check .any closedMixed = some true ∧ Subtype .any closedMixed :=
  ⟨rfl,RecordDecision.check_sound _ _ rfl⟩

#guard RecordDecision.check .any (.union (.arrow .unit .bool) (.record .nil)) == some true
#guard RecordDecision.check .any (.union .int .bool) == some false

end Yulang.Goal.RecordUnionChecksC709
