import Goal.ClosedBounds

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordMeetChecksC710

abbrev takeInt : Demand := .record (.cons 0 .int .nil)
abbrev takeBool : Demand := .record (.cons 1 .bool .nil)
abbrev wanted : MonoTy := .arrow (.inter takeInt takeBool) .unit
abbrev acceptInt : MonoTy := .arrow takeInt .unit
abbrev rejectExtra : MonoTy := .arrow (.record (.cons 2 .unit .nil)) .unit

theorem split_record_intersection_is_supported :
    RecordDecision.supported wanted = true := rfl

theorem passes_strict_subset : RecordDecision.check acceptInt wanted = some true := rfl

theorem rejects_absent_field : RecordDecision.check rejectExtra wanted = some false := rfl

theorem negative_is_all_cast_order : ¬ Subtype rejectExtra wanted := by
  intro contrary
  have must := (RecordDecision.check_exact rejectExtra wanted split_record_intersection_is_supported).mpr contrary
  rw [rejects_absent_field] at must
  cases must

/-- Only first-visible fields contribute to the effective demand. A
duplicate hidden field does not mask the actual Unit left of it. -/
abbrev left : RecordTy Empty .demand := .cons 0 .unit (.cons 0 .bool .nil)
abbrev right : RecordTy Empty .demand := .cons 0 .int (.cons 0 (.nominal 7) (.cons 2 .any .nil))

theorem combined_first_payload :
    CastExtension.fieldAt (RecordMeet.combineFields right left) 0 = some (.inter .unit .int) := rfl

theorem disjoint_right_payload_remains :
    CastExtension.fieldAt (RecordMeet.combineFields right left) 2 = some .any := rfl

def packet : Scheme := ⟨0,[.subtype (acceptInt.subst (fun _ k => Empty.elim k)) (wanted.subst (fun _ k => Empty.elim k))],.unit⟩

theorem packet_is_accepted_exactly :
    LexicalWitness.hasWitness packet = true ∧ ∃ t, packet.Instance t :=
  ⟨rfl,LexicalWitness.witnessed _ rfl⟩

#print axioms split_record_intersection_is_supported
#print axioms negative_is_all_cast_order
#print axioms combined_first_payload
#print axioms packet_is_accepted_exactly
end Yulang.Goal.RecordMeetChecksC710
