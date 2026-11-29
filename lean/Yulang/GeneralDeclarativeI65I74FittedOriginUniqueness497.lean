import Yulang.GeneralDeclarativeI65I74OriginalWhereInventory497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)

theorem a_fitting_native_slot_has_one_open_origin_payload497
    {p : FullProblem} {a b : OpenOriginPoint497} {slot : Nat} (m : I72.Model)
    (fit : Fits p.old.state m)
    (left : OriginalOriginPoint497 p.old.state.core.origins slot a)
    (right : OriginalOriginPoint497 p.old.state.core.origins slot b) :
    a.label = b.label ∧ a.field = b.field ∧ a.tail = b.tail := by
  obtain ⟨u,pos,us,ue⟩ := left
  obtain ⟨v,qos,vs,ve⟩ := right
  have nativeU := fit.2 u (List.mem_of_getElem? pos)
  have nativeV := fit.2 v (List.mem_of_getElem? qos)
  rw [us,ue] at nativeU
  rw [vs,ve] at nativeV
  have same := nativeU.symm.trans nativeV
  simpa [openTerm] using same

theorem fitted_spans_agree_on_the_semantic_input_but_not_necessarily_the_source_indices497
    {p : FullProblem} {a b : RawWhereSpan494} (m : I72.Model) (fit : Fits p.old.state m)
    (left : OriginalSpanOrigins497 p.old a) (right : OriginalSpanOrigins497 p.old b) :
    a.root = b.root ∧ a.label = b.label ∧ a.field = b.field ∧ a.tail = b.tail := by
  have sameRoot : a.root = b.root := by simpa using left.1.symm.trans right.1
  have modes (mode : Mode) := a_fitting_native_slot_has_one_open_origin_payload497 m fit
    (left.2 mode) (sameRoot ▸ right.2 mode)
  have ll := modes .lower
  have cc := modes .actual
  have uu := modes .upper
  have fields : a.field = b.field := by
    rcases a with ⟨_,_,⟨l,c,u⟩,_,_⟩
    rcases b with ⟨_,_,⟨l',c',u'⟩,_,_⟩
    exact (iff_of_eq (Capture.mk.injEq ..)).mpr ⟨ll.2.1,cc.2.1,uu.2.1⟩
  have tails : a.tail = b.tail := by
    rcases a with ⟨_,_,_,⟨l,c,u⟩,_⟩
    rcases b with ⟨_,_,_,⟨l',c',u'⟩,_⟩
    exact (iff_of_eq (Capture.mk.injEq ..)).mpr ⟨ll.2.2,cc.2.2,uu.2.2⟩
  exact ⟨sameRoot,ll.1,fields,tails⟩

theorem a_fitting_original_cell_cannot_report_two_different_source_where_digests497
    {p : FullProblem} {t : Table} {i : Nat} {a b : OriginalAvailabilityReceipt497}
    (att : Attached p.old.state.core.current.ordinary t) (m : I72.Model) (fit : Fits p.old.state m)
    (left : OriginalAvailabilityMeaning497 att i a) (right : OriginalAvailabilityMeaning497 att i b) :
    a.claim = b.claim ∧ a.digest = b.digest ∧ a.availability = b.availability := by
  have source (r : OriginalAvailabilityReceipt497) (x : OriginalAvailabilityMeaning497 att i r) :
      OriginalSpanOrigins497 p.old r.span := by
    have span := availability_meaning_implies_its_own_full_span497 x
    exact ⟨span.1,fun mode => (span.2.2.2.2 mode).1⟩
  obtain ⟨root,label,field,tail⟩ :=
    fitted_spans_agree_on_the_semantic_input_but_not_necessarily_the_source_indices497
      m fit (source a left) (source b right)
  have shapes : a.span.names .lower = b.span.names .lower := by
    simp [RawWhereSpan494.names,root,label,field,tail]
  have claim := the_original_literal_cell_supplies_at_most_one_claim497 left.2.1
    (shapes.symm ▸ right.2.1) (left.1.trans right.1.symm)
  have site (r : OriginalAvailabilityReceipt497) (x : OriginalAvailabilityMeaning497 att i r) :
      r.digest = originalWhereDigest496 p r.span r.claim := by
    rcases r with ⟨s,c,avail,dig⟩
    cases avail <;> exact x.2.2.2.2
  have dig := (site a left).trans ((site b right).trans (by
    simp [originalWhereDigest496,spanWhereQuery494,claim,tail])).symm
  refine ⟨claim,dig,?_⟩
  have sameDemand : (spanWhereQuery494 p a.span).demand = (spanWhereQuery494 p b.span).demand := by
    simp [spanWhereQuery494,tail]
  obtain ⟨spanA,claimA,statusA,digA⟩ := a
  obtain ⟨spanB,claimB,statusB,digB⟩ := b
  cases statusA <;> cases statusB
  · rfl
  · exfalso
    have delayed := left.2.2.2.1
    have ready := right.2.2.2.1
    rw [← sameDemand] at ready
    have no := (checked_projected_lower_matches_where_delay496 att spanA).mpr delayed
    have yes := (checked_projected_lower_matches_where_readiness496 att spanA).mpr ready
    rw [no] at yes
    cases yes
  · exfalso
    have ready := left.2.2.2.1
    have delayed := right.2.2.2.1
    rw [← sameDemand] at delayed
    have no := (checked_projected_lower_matches_where_delay496 att spanA).mpr delayed
    have yes := (checked_projected_lower_matches_where_readiness496 att spanA).mpr ready
    rw [no] at yes
    cases yes
  · rfl

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
