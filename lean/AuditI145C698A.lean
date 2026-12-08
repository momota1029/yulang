import Yulang.I145NameBoundsC698
import Yulang.I145LexicalBoundsC698
import Yulang.I145ConstructorBoundsC698
import Yulang.I145VisitBoundsC698
import Yulang.I145NoStrayC698
import Yulang.I145ConstructorRelationC698
import Yulang.I145ExactCallsC698

#print axioms Yulang.I145.C698.Alloc.choose_bounds
#print axioms Yulang.I145.C698.Alloc.collect_bounds
#print axioms Yulang.I145.C698.Alloc.fold_meet_bounds
#print axioms Yulang.I145.C698.Alloc.lambda_bounds
#print axioms Yulang.I145.C698.Alloc.applyFrame_bounds
#print axioms Yulang.I145.C698.Alloc.apply_bounds
#print axioms Yulang.I145.C698.Alloc.projection_bounds
#print axioms Yulang.I145.C698.Alloc.field_bounds
#print axioms Yulang.I145.C698.Alloc.request_bounds
#print axioms Yulang.I145.C698.Relation.all_append
#print axioms Yulang.I145.C698.Relation.oneAppended
#print axioms Yulang.I145.C698.Relation.literal_at
#print axioms Yulang.I145.C698.Relation.empty_at
#print axioms Yulang.I145.C698.Relation.mono_at
#print axioms Yulang.I145.C698.Relation.pair_at
#print axioms Yulang.I145.C698.Relation.record_at
#print axioms Yulang.I145.C698.Relation.field_at
#print axioms Yulang.I145.C698.Relation.variant_at
#print axioms Yulang.I145.C698.Relation.proj_at
#print axioms Yulang.I145.C698.Relation.fixed_at
#print axioms Yulang.I145.C698.Alloc.needs_mono
#print axioms Yulang.I145.C698.Alloc.bounds_mono
#print axioms Yulang.I145.C698.Alloc.frame_mono
#print axioms Yulang.I145.C698.Alloc.step_mono
#print axioms Yulang.I145.C698.Alloc.no_frame
#print axioms Yulang.I145.C698.Alloc.needNil
#print axioms Yulang.I145.C698.Alloc.needAppend
#print axioms Yulang.I145.C698.Alloc.needOne
#print axioms Yulang.I145.C698.Alloc.needFilter
#print axioms Yulang.I145.C698.Alloc.valBounds
#print axioms Yulang.I145.C698.Alloc.effBounds
#print axioms Yulang.I145.C698.Alloc.valBounds_right
#print axioms Yulang.I145.C698.Alloc.step_pure
#print axioms Yulang.I145.C698.Alloc.step_purify
#print axioms Yulang.I145.C698.Alloc.step_combine
#print axioms Yulang.I145.C698.Alloc.renTy
#print axioms Yulang.I145.C698.Alloc.renRow
#print axioms Yulang.I145.C698.Alloc.renCode
#print axioms Yulang.I145.C698.Alloc.renNeed
#print axioms Yulang.I145.C698.Alloc.renStep
#print axioms Yulang.I145.C698.Alloc.saved_mono
#print axioms Yulang.I145.C698.Alloc.env_mono
#print axioms Yulang.I145.C698.Alloc.consEnv
#print axioms Yulang.I145.C698.Alloc.move_keeps_range
#print axioms Yulang.I145.C698.Alloc.use_consistent
#print axioms Yulang.I145.C698.Alloc.each_name
#print axioms Yulang.I145.C698.Alloc.each_rel
#print axioms Yulang.I145.C698.Alloc.within_subset
#print axioms Yulang.I145.C698.Alloc.row_rename_names
#print axioms Yulang.I145.C698.Alloc.ty_rename_names
#print axioms Yulang.I145.C698.Alloc.row_subst_names
#print axioms Yulang.I145.C698.Alloc.ty_subst_names
#print axioms Yulang.I145.C698.Alloc.code_bound_subst
#print axioms Yulang.I145.C698.Alloc.code_mono
#print axioms Yulang.I145.C698.Alloc.arrow_bounds
#print axioms Yulang.I145.C698.Alloc.varBounds
#print axioms Yulang.I145.C698.Alloc.pureBounds
#print axioms Yulang.I145.C698.Alloc.selectBounds
#print axioms Yulang.I145.C698.Alloc.joinBounds
#print axioms Yulang.I145.C698.Alloc.mergeBounds
#print axioms Yulang.I145.C698.Alloc.meetBounds
#print axioms Yulang.I145.C698.Alloc.joinWithoutEmpty_subset
#print axioms Yulang.I145.C698.Alloc.cleanRow_subset
#print axioms Yulang.I145.C698.Alloc.cleanTy_subset
#print axioms Yulang.I145.C698.Alloc.cutoff_classifies
#print axioms Yulang.I145.C698.Alloc.code_renames_into_public
#print axioms Yulang.I145.C698.Alloc.joined_named
#print axioms Yulang.I145.C698.Alloc.substitution_keeps_names
#print axioms Yulang.I145.C698.Alloc.substituted_visible
#print axioms Yulang.I145.C698.Alloc.cleanCode_visible
#print axioms Yulang.I145.C698.Alloc.closed_row_pipeline_names
#print axioms Yulang.I145.C698.Alloc.checked_can_never_hide_slot
#print axioms Yulang.I145.C698.Alloc.public_minus_bounded
#print axioms Yulang.I145.C698.Alloc.handler_bounds
#print axioms Yulang.I145.C698.Alloc.appendEnv
#print axioms Yulang.I145.C698.Alloc.visited_bound
#print axioms Yulang.I145.C698.Alloc.closed_visited_bound
