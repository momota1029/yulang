import Yulang.GeneralDeclarativeI65I74G12FixedProof526
import Yulang.GeneralDeclarativeI65I74RoleDefaultEntry420

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (liftProblem)
open ResidualScope508 (originalEventRows509 decodeRowWrite509
  physical_event_rows_reencode_the_same_demand_writes509)
open RoleDefault420 (DefaultPacket actual_event_has_only_its_original_output420)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401)

theorem every_original_ordered_named_B6_output_tape_is_encoded_the_same_way_without_its_old_atlas526
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q)
    (ident : f.decl.Identified)
    (out : ∀ i : Fin q.demand.outputs.length, NamedMixedOutput401 s.b6 f i) :
    produceAuthoredOutputs526 f ident = some (List.ofFn fun i =>
      decodeRowWrite509 (⟨q,f,i,out i⟩ : RetainedEquation s)) := by
  apply (output_tape_compiler_reflects_every_original_body_at_its_original_order526 ..).mpr
  exact ⟨fun i => ⟨(out i).body,(out i).supplied,(out i).plan,(out i).rhs,(out i).formed⟩,rfl⟩

theorem every_original_C420_default_packet_compiles_to_its_same_exact_retained_write526
    {p : Checker408.Problem} (a : DefaultPacket p) :
    produceAuthoredOutputs526 a.declaration.frame
      (a.declaration.checked.2 _ (List.mem_of_getElem? a.declaration.authored)).identified =
      some [a.retained.write] := by
  have same := every_original_ordered_named_B6_output_tape_is_encoded_the_same_way_without_its_old_atlas526
    a.event.frame (a.declaration.checked.2 _ (List.mem_of_getElem? a.declaration.authored)).identified a.event.outputs
  have actual : (List.ofFn fun i => decodeRowWrite509 (⟨p.root,a.event.frame,i,a.event.outputs i⟩ :
      RetainedEquation p.state)) = Check408.encodedEventWrites a.event := by
    rw [←physical_event_rows_reencode_the_same_demand_writes509 (p := liftProblem p) a.event]
    simp only [originalEventRows509,List.map_ofFn]
    rfl
  rw [actual,actual_event_has_only_its_original_output420 a] at same
  exact same

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
