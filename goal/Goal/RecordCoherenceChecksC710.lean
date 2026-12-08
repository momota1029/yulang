import Goal.RecordCoherence

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordCoherenceChecksC710

open AtomicCoherence

abbrev known : MonoTy :=
  .record (.cons 3 (.union .int .bool) (.cons 5 (.record (.cons 2 .unit .nil)) .nil))

abbrev twoRecordsAndAtom : Demand :=
  .inter (.nominal 19) (.inter (.record (.cons 3 .int .nil))
    (.record (.cons 5 (.record (.cons 2 .unit .nil)) .nil)))

abbrev missingTail : Demand := .record (.cons 3 .int .nil)

theorem nested_and_mixed_negative_views :
    Guarantee twoRecordsAndAtom known := RecordCoherence.check_sound _ _ rfl

theorem missing_a_positive_field : ¬ Guarantee missingTail known := by
  intro passed
  have impossible := (RecordCoherence.check_exact missingTail known rfl).mpr passed
  cases impossible

abbrev twoShapes : MonoTy :=
  .union (.record (.cons 0 .int (.cons 1 .bool .nil)))
    (.record (.cons 0 .bool (.cons 2 .unit .nil)))

theorem shared_output_shape_is_prepared :
    Guarantee (.record (.cons 0 .bool .nil)) twoShapes :=
  RecordCoherence.prepared_sound _ _ rfl

theorem incompatible_hidden_duplicates_do_not_contribute :
    ¬ Guarantee (.record (.cons 0 .int (.cons 0 .bool .nil)))
      (.record (.cons 0 .bool .nil)) := by
  intro passed
  have no := (RecordCoherence.check_exact _ _ rfl).mpr passed
  cases no

theorem demand_never_still_covers_all_fields :
    Guarantee (.inter .int .never) known := RecordCoherence.check_sound _ _ rfl

#print axioms nested_and_mixed_negative_views
#print axioms missing_a_positive_field
#print axioms shared_output_shape_is_prepared
#print axioms incompatible_hidden_duplicates_do_not_contribute
end Yulang.Goal.RecordCoherenceChecksC710
