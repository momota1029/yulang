import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeI65I75ProjectedCoreRetention426

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDictionaryAssociatedProvenance (Body lookup lookup_exact)
open CommonNominalFullCarrier (Equivalent)
open ProjectedCore425 (Output RequiredRetention426 original_core_and_required_rows_produce_same_model_meaning426)

theorem original_observation_uses_the_actual_named_explicit_equation_not_a_replacement528
    {s q} {f : AuthoredBodyFrame393 s q} {i}
    (o : OriginalProjection528 f i) (id : f.decl.Identified) :
    lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some (.explicit o.eq) :=
  (lookup_exact _ _ id.2.2.1 _ _).mpr (.explicit o.eq o.authored o.named)

theorem an_observation_reads_only_the_actual_center_type_but_not_native_syntax_or_endpoints528
    (w : ProjectionWire528) (left right : Model)
    (same : (left.assignment w.center).1 = (right.assignment w.center).1) :
    readActualProjection528 w left = readActualProjection528 w right := by
  simp [readActualProjection528,same]

def wireForOldRequired528 {s atlas q i} (o : Output s atlas q i) : ProjectionWire528 :=
  ⟨q.occurrence,o.ordinal,0,i.val,q.demand.outputs[i].target,q.demand.outputs[i].name,
    o.assoc.id,o.fieldBinder,o.tailBinder,o.label,.required,[],
    o.arg.lower,o.arg.center,o.arg.upper,o.head.lower.field,o.head.lower.residual,
    o.head.upper.field,o.head.upper.residual,o.head.lower.origin.issuer,o.head.upper.origin.issuer⟩

theorem old_required_B6_and_new_required_observation_read_the_same_actual_value_and_target528
    {s atlas q i} (old : Output s atlas q i) (retained : RequiredRetention426 old)
    (m : Model) (fit : GeneralDeclarativeI65.Fits s m) :
    ((wireForOldRequired528 old).occurrence,(wireForOldRequired528 old).declarationOrdinal,
      (wireForOldRequired528 old).outputOrdinal,(wireForOldRequired528 old).target) =
       (q.occurrence,old.ordinal,i.val,q.demand.outputs[i].target) ∧
    ∃ v, old.valueAt m = some (q.occurrence,old.ordinal,i.val,q.demand.outputs[i].target,v) ∧
      readActualProjection528 (wireForOldRequired528 old) m = some v ∧
      Equivalent (m.assignment (wireForOldRequired528 old).target).1 v := by
  obtain ⟨_,v,actual,typed,atTarget⟩ :=
    original_core_and_required_rows_produce_same_model_meaning426 old retained m fit
  exact ⟨rfl,v,typed,actual,atTarget⟩

theorem exact_legacy_required_retention_already_satisfies_the_identical_new_address528
    {s atlas q i} (old : Output s atlas q i) (retained : RequiredRetention426 old)
    (m : Model) (fit : GeneralDeclarativeI65.Fits s m) :
    RetainedProjectionMeans528 (wireForOldRequired528 old) m := by
  obtain ⟨_,v,_,actual,exact⟩ :=
    old_required_B6_and_new_required_observation_read_the_same_actual_value_and_target528 old retained m fit
  exact ⟨v,actual,exact⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
