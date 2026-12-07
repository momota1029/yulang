import Yulang.I143TagBundles681

namespace Yulang.I143.C681.AdaptiveTagsAudit
open Rectangles (T)
open Common (Row)
open AdaptiveTags (swap tags)
open TagEquivariance (ty environment)

theorem swap_does_not_rename_record_fields_or_effect_rows (rin rout : Row) :
    ty (swap 3 9) (.record 3 (.arrow (.variant 3 .bottom) rin (.variant 9 .top) rout) .top) =
      .record 3 (.arrow (.variant 9 .bottom) rin (.variant 3 .top) rout) .top := by rfl

private def E : CommonFinite.Environment Row :=
  ⟨fun _ => .variant 3 .bottom,fun _ => [.variant 3,.arrow,.records]⟩

theorem swap_moves_variant_role_heads_only :
    (environment (swap 3 9) E).roles 0 = [.variant 9,.arrow,.records] := by rfl

theorem literal_support_includes_nested_tags :
    tags (.record 3 (.arrow (.variant 4 .bottom) Common.rowEmpty
      (.variant 12 .top) Common.rowEmpty) .top) = [4,12] := rfl

theorem aliases_reuse_first_fresh :
    TagSlots.normalize [4,12] 13 [77,4,77,78] = [13,4,13,16] := by
  simp [TagSlots.normalize,swap]

theorem swap_later_collision_preserves_aliases :
    TagSlots.normalize [4,12] 13 [20,13,20,13] = [13,14,13,14] := by
  simp [TagSlots.normalize,swap]

end Yulang.I143.C681.AdaptiveTagsAudit

#print axioms Yulang.I143.C681.TagEquivariance.ty_twice
#print axioms Yulang.I143.C681.TagEquivariance.environment_twice
#print axioms Yulang.I143.C681.TagEquivariance.step
#print axioms Yulang.I143.C681.TagEquivariance.probe
#print axioms Yulang.I143.C681.TagEquivariance.order
#print axioms Yulang.I143.C681.AdaptiveTags.fixes
#print axioms Yulang.I143.C681.AdaptiveTags.target_exact
#print axioms Yulang.I143.C681.AdaptiveTags.source_exact
#print axioms Yulang.I143.C681.AdaptiveTags.repeated_config
#print axioms Yulang.I143.C681.TagSlots.length_eq
#print axioms Yulang.I143.C681.TagSlots.range
#print axioms Yulang.I143.C681.TagSlots.invariant
#print axioms Yulang.I143.C681.TagSlots.bounded_exact
#print axioms Yulang.I143.C681.TagBundles.alias_invariant
#print axioms Yulang.I143.C681.TagBundles.all_bundles_exact
#print axioms Yulang.I143.C681.TagBundles.failure_bundles_exact
#print axioms Yulang.I143.C681.AdaptiveTagsAudit.swap_does_not_rename_record_fields_or_effect_rows
#print axioms Yulang.I143.C681.AdaptiveTagsAudit.swap_moves_variant_role_heads_only
#print axioms Yulang.I143.C681.AdaptiveTagsAudit.literal_support_includes_nested_tags
#print axioms Yulang.I143.C681.AdaptiveTagsAudit.aliases_reuse_first_fresh
#print axioms Yulang.I143.C681.AdaptiveTagsAudit.swap_later_collision_preserves_aliases
