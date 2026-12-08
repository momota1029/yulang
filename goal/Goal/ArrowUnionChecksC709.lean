import Goal.ClosedBounds

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ArrowUnionChecksC709

def source : MonoTy := .arrow .int .int
def target : MonoTy := .union (.arrow .int .int) (.arrow .bool .bool)
def control : MonoTy := .arrow .unit .int

theorem prepared_target :
    ArrowUnion.prepare target = .arrow (.inter .int .bool) (.union .int .bool) := by
  simp [target,ArrowUnion.prepare,ArrowUnion.fuse] <;> rfl

theorem representation_keeps_every_observation (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k target ↔ q.holdsAt c k (.arrow (.inter .int .bool) (.union .int .bool)) := by
  simpa only [prepared_target] using (ArrowUnion.observations target c k q).symm

theorem union_of_functions_now_checked :
    SubtypeWitness.checkAt 50 source target = false ∧
      RecordDecision.check source target = some true ∧ Subtype source target := by
  have witness : RecordDecision.check source target = some true := by
    unfold RecordDecision.check
    dsimp only
    rw [prepared_target]
    rfl
  exact ⟨rfl,witness,RecordDecision.check_sound _ _ witness⟩

theorem distinct_head_control :
    RecordDecision.check control target = some false ∧ ¬ Subtype control target := by
  have rejected : RecordDecision.check control target = some false := by
    unfold RecordDecision.check
    dsimp only
    rw [prepared_target]
    rfl
  refine ⟨rejected,?_⟩
  intro bad
  have support : RecordDecision.supported target = true := by
    unfold RecordDecision.supported
    rw [prepared_target]
    rfl
  have impossible := (RecordDecision.check_exact _ _ support).mpr bad
  rw [rejected] at impossible
  cases impossible

#guard RecordDecision.check (.arrow .int .unit) target == some false
#guard RecordDecision.check
  (.record (.cons 3 (.arrow .int .int) .nil))
  (.record (.cons 3 (.union .never target) .nil)) == some true
#guard RecordDecision.check
  (.arrow .int (.arrow .bool .int))
  (.union (.arrow .int (.arrow .bool .bool)) (.arrow .int (.arrow .unit .int))) == some true

end Yulang.Goal.ArrowUnionChecksC709
