import Yulang.I143AllTypeSupport681

namespace Yulang.I143.C681.AllTypeSupportAudit
open Common (Row Ty)
open CommonSyntax (State Layer)
open AdaptiveTags (tags)
open StableTagSupport (supported)

private def previous : Yulang.RegularInferenceModel.State Row :=
  .node (.variant 15 (.node .bottom))

private def body : List (Layer Row (Nat ⊕ State Row)) :=
  [.inter (.variant 4 (.inl 0)) (.variant 12 (.inr (.legacy previous)))]

def mixed : Ty :=
  .arrow (.block body 0) Common.rowEmpty (.legacy previous) Common.rowEmpty

theorem old_and_external_states_have_uniform_support :
    ∃ S : List Nat, supported mixed S ∧ 4 ∈ S ∧ 12 ∈ S ∧ 15 ∈ S := by
  obtain ⟨S,held⟩ := AllTypeSupport.any_support mixed
  have allFour : 4 ∈ tags (Common.observeTy 4 mixed) := by cbv; repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have allTwelve : 12 ∈ tags (Common.observeTy 4 mixed) := by cbv; repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have allFifteen : 15 ∈ tags (Common.observeTy 4 mixed) := by cbv; repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact ⟨S,held,held 4 allFour,held 4 allTwelve,held 4 allFifteen⟩

end Yulang.I143.C681.AllTypeSupportAudit

#print axioms Yulang.I143.C681.ReferenceSupport.eval
#print axioms Yulang.I143.C681.ReferenceSupport.captured_finite
#print axioms Yulang.I143.C681.ReferenceSupport.node_finite
#print axioms Yulang.I143.C681.ReferenceSupport.block_finite
#print axioms Yulang.I143.C681.AllTypeSupport.state_finite
#print axioms Yulang.I143.C681.AllTypeSupport.any_support
#print axioms Yulang.I143.C681.AllTypeSupport.arbitrary_upper_one_test
#print axioms Yulang.I143.C681.AllTypeSupportAudit.old_and_external_states_have_uniform_support
