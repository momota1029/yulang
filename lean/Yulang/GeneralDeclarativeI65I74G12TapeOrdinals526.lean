import Yulang.GeneralDeclarativeI65I74G12PreservesG11526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDictionaryAssociatedProvenance (Body lookup)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

theorem exact_output_tape_preserves_its_full_original_length526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {writes : List Check408.Write}
    (accepted : ExactAuthoredOutputTape526 f writes) :
    writes.length = q.demand.outputs.length := by
  obtain ⟨slots,rfl⟩ := accepted
  simp

theorem each_list_number_is_the_exact_original_wire_of_that_number526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {writes : List Check408.Write}
    (accepted : ExactAuthoredOutputTape526 f writes) (i : Fin q.demand.outputs.length) :
    ∃ slot : AuthoredOutputSlot526 f i, writes[i.val]? = some slot.wire := by
  obtain ⟨slots,rfl⟩ := accepted
  refine ⟨slots i,?_⟩
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem exact_tape_cannot_hide_an_extra_ordinal_after_the_last_original_output526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {writes : List Check408.Write}
    (accepted : ExactAuthoredOutputTape526 f writes)
    (n : Nat) (outside : q.demand.outputs.length ≤ n) :
    writes[n]? = none := by
  apply List.getElem?_eq_none
  rwa [exact_output_tape_preserves_its_full_original_length526 accepted]

theorem every_accepted_ordinal_uses_the_declaration_lookup_for_its_own_name526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {writes : List Check408.Write}
    (identified : f.decl.Identified) (accepted : ExactAuthoredOutputTape526 f writes)
    (i : Fin q.demand.outputs.length) :
    ∃ slot : AuthoredOutputSlot526 f i,
      writes[i.val]? = some slot.wire ∧
      lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some slot.body := by
  obtain ⟨slot,atOrdinal⟩ := each_list_number_is_the_exact_original_wire_of_that_number526 accepted i
  exact ⟨slot,atOrdinal,(GeneralDictionaryAssociatedProvenance.lookup_exact _ _ identified.2.2.1 _ _).mpr slot.origin⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
