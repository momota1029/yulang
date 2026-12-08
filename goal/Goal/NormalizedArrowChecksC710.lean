import Goal.ClosedBounds

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.NormalizedArrowChecksC710

abbrev reqA : Demand := .arrow .int .unit
abbrev reqB : Demand := .arrow .bool .unit
abbrev wanted : MonoTy := .union (.arrow reqA .unit) (.arrow reqB .unit)
abbrev source : MonoTy := ArrowUnion.prepare wanted

theorem old_positive_paths_miss :
    SubtypeWitness.checkAt (GroundCheck.nodeCount source+GroundCheck.nodeCount wanted) source wanted = false ∧
      RecordDecision.check source wanted = none := ⟨rfl,rfl⟩

theorem supported_fragment_has_not_been_inflated : RecordDecision.supported wanted = false := rfl

theorem higher_order_join_is_now_checked : SubtypeWitness.check source wanted = true := rfl

theorem arbitrary_casts_are_preserved : Subtype source wanted :=
  SubtypeWitness.check_sound _ _ higher_order_join_is_now_checked

abbrev packaged : Scheme :=
  ⟨0,[.subtype
    (source.subst (fun _ v => Empty.elim v))
    (wanted.subst (fun _ v => Empty.elim v))],.unit⟩

theorem checked_packet_has_a_model : ∃ u, packaged.Instance u :=
  LexicalWitness.witnessed _ rfl

#print axioms old_positive_paths_miss
#print axioms arbitrary_casts_are_preserved
#print axioms checked_packet_has_a_model
end Yulang.Goal.NormalizedArrowChecksC710
