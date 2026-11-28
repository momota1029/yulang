import Yulang.GeneralDeclarativeI65I74G06ConcreteEntry499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498

/-- The unchanged fixed local G06 goal with all of its original
independent input conditions. No extra correlation source is supplied. -/
theorem fixed_g06_goal_holds_with_the_original_concrete_dispatcher500 : G06Goal := by
  intro p
  refine ⟨checkG06ConcreteEnvelope499 p, ?_, ?_, ?_, ?_, ?_⟩
  · intro t frame conflict old wire
    exact concrete_g06_public_entry_keeps_original_flat_behavior499 p t frame conflict old wire
  · intro t frame conflict old report oldWire newWire
    exact concrete_g06_public_entry_rejects_crossed_report_and_witness_tags499
      p t frame conflict old oldWire report newWire
  · intro t frame conflict
    exact (actual_raw_root_k2_is_both_exact_and_prioritized_by_concrete_entry499 p t frame conflict).1
  · intro t frame conflict report wire root notRoot
    exact (actual_raw_root_k2_is_both_exact_and_prioritized_by_concrete_entry499
      p t frame conflict).2 root report wire notRoot
  · intro t frame conflict completed source allowed known support authority conflicts
    exact ⟨fun r w yes =>
      concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
        support authority conflicts r w yes,
      fun r meaning => (concrete_g06_local_entry_has_exact_original_wire_iff499
        support authority conflicts r).mpr meaning⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
