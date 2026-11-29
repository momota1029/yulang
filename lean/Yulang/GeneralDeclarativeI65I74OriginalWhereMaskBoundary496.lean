import Yulang.GeneralDeclarativeI65I74OriginalWhereVisibility496
import Yulang.GeneralDeclarativeI65I74OriginalMaskTriplet495

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Ready)
open GeneralDeclarativeHead320 (byMode)
open CommonNominalFullCarrier (Equivalent mask)
open RetainedFull445 (FullProblem)

theorem an_original_certified_mask_triplet_has_the_same_ready_report496
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {t : Table} {w : OriginalMaskTripletWire495}
    (attached : Attached p.old.state.core.current.ordinary t)
    (clean : checkOriginalMaskTriplet495 p a c t w = true)
    (fieldInt : checkBackedScalarInt496 p.old.state.core.current.ordinary t a.field.center = true)
    (m : I72.Model) (fit : Fits p.old.state m) (place : Placement) :
    checkOriginalWhereReport496 p a c t
      (.lowerReady (originalWhereDigest496 p a c)) = true ∧
      (∃ f, OriginalWhereFrame496 p a c f) ∧
      ∀ (n : I72.Model), Fits p.old.state n → ∀ mode,
        Equivalent (mask [a.label] (n.assignment (byMode a.root mode)).1)
          (n.assignment (byMode a.tail mode)).1 := by
  obtain ⟨safe,f,cell,ord,capture,matched,clause,kids,ready,semantic⟩ :=
    checked_three_backed_names_keep_one_original_where_frame495 attached clean place
  obtain ⟨oldRaw,source,_,_⟩ := (check_original_mask_triplet_exact495 p a c t w).mp clean
  have raw := original_explicit_range_is_still_a_valid_span496 oldRaw
  have prepared : originalPreparedWhere496 attached a c :=
    ⟨safe,original_correlated_shape_gives_its_field_locator496 raw source,
      fitting_original_int_field_excludes_every_projected_scalar_mismatch496 attached raw m fit,raw,
      (check_backed_int_exact496 attached a.field.center).mp fieldInt⟩
  exact ⟨(check_original_where_report_exact496 attached a c _).mpr ⟨prepared,ready,rfl⟩,
    ⟨f,cell,ord,capture,matched,clause,kids⟩,semantic⟩

theorem known_original_lower_can_be_incompatible_with_a_same_named_mask496
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {t : Table} {w : AliasLinkedWidthReceipt495}
    (attached : Attached p.old.state.core.current.ordinary t)
    (report : checkOriginalWhereReport496 p a c t
      (.lowerReady (originalWhereDigest496 p a c)) = true)
    (width : checkOriginalAliasLinkedWidth495 p.old a .lower t w = true)
    (shadow : a.label ∈ w.width.fields.map Prod.fst) :
    Ready (support attached) (spanWhereQuery494 p a).demand ∧
    ∀ m : I72.Model, Fits p.old.state m →
      ¬ Equivalent (mask [a.label] (m.assignment a.root.lower).1)
        (m.assignment a.tail.lower).1 := by
  refine ⟨((check_original_where_report_exact496 attached a c _).mp report).2.1,?_⟩
  intro m fit same
  exact ((alias_linked_width_mask_name_agrees_exactly_if_unshadowed495
      attached width m fit).mp same) shadow

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
