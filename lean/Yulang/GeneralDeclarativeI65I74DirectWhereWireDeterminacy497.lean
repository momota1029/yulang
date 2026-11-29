import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereCheck497
import Yulang.GeneralDeclarativeI65I74FittedOriginUniqueness497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)

theorem a_direct_report_has_only_one_wire_at_the_same_exact_physical_position497
    {p : FullProblem} {t : Table} {a b : OriginalAvailabilityWire497}
    (atSameCell : a.index = b.index) (sameOrigins : a.originIndices = b.originIndices)
    (ha : checkDirectOriginalWhereWire497 p t (.availability a) = true)
    (hb : checkDirectOriginalWhereWire497 p t (.availability b) = true) :
    a = b := by
  have ma := (direct_original_where_check_iff_independent_meaning497 ..).mp ha
  have safe := availability_wire_meaning_is_off_the_actual_raw_root497 ma
  obtain ⟨left,r,first,eqR⟩ := ma
  obtain ⟨att,s,second,eqS⟩ := (direct_original_where_check_iff_independent_meaning497 ..).mp hb
  have firstRead : directOriginalAvailabilityAt497 p t a.index a.originIndices = some r := by
    have idx := congrArg OriginalAvailabilityWire497.originIndices eqR
    exact (direct_original_availability_has_exact_indexed_meaning497
      left safe a.index a.originIndices r).mpr ⟨idx,first⟩
  have secondRead := (direct_original_availability_has_exact_indexed_meaning497 att safe b.index b.originIndices s).mpr
    ⟨congrArg OriginalAvailabilityWire497.originIndices eqS,second⟩
  rw [atSameCell,sameOrigins,secondRead] at firstRead
  have eq : s = r := Option.some.inj firstRead
  exact eqR.symm.trans (eq ▸ eqS)

theorem two_accepted_availability_wires_at_one_fitting_cell_have_the_same_where_state497
    {p : FullProblem} {t : Table} {a b : OriginalAvailabilityWire497}
    (m : I72.Model) (fit : Fits p.old.state m) (atSameCell : a.index = b.index)
    (ha : checkDirectOriginalWhereWire497 p t (.availability a) = true)
    (hb : checkDirectOriginalWhereWire497 p t (.availability b) = true) :
    a.state = b.state ∧ a.whereDigest = b.whereDigest := by
  have ma := (direct_original_where_check_iff_independent_meaning497 ..).mp ha
  have safe := availability_wire_meaning_is_off_the_actual_raw_root497 ma
  obtain ⟨left,r,first,eqR⟩ := ma
  obtain ⟨right,s,second,eqS⟩ := (direct_original_where_check_iff_independent_meaning497 ..).mp hb
  have sRead := (direct_original_availability_has_exact_indexed_meaning497 right safe b.index b.originIndices s).mpr
    ⟨congrArg OriginalAvailabilityWire497.originIndices eqS,second⟩
  have secondWithLeft := (direct_original_availability_has_exact_indexed_meaning497 left safe
    b.index b.originIndices s).mp sRead |>.2
  have agree := a_fitting_original_cell_cannot_report_two_different_source_where_digests497
    left m fit first (atSameCell.symm ▸ secondWithLeft)
  exact ⟨(congrArg OriginalAvailabilityWire497.state eqR).symm.trans
      (agree.2.2.trans (congrArg OriginalAvailabilityWire497.state eqS)),
    (congrArg OriginalAvailabilityWire497.whereDigest eqR).symm.trans
      (agree.2.1.trans (congrArg OriginalAvailabilityWire497.whereDigest eqS))⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
