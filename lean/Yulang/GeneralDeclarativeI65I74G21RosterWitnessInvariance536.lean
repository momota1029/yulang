import Yulang.GeneralDeclarativeI65I74G21AutomaticRoster536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (Model Fits)
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.CandidateTape485

private theorem reconstruct_whole_input_of_a_read_seat536 {p i w out}
    (seen : readProjectedSeat536 p i w = some out) :
    projectAllAuthoredInputs536 p.old.state.core p.old.root i w.inputs = some out.queries := by
  have point := projected_seat_reflects_the_two_actual_roster_coordinates536.mp seen
  exact project_all_inputs_exactly_retains_their_original_authorities536.mpr point.2.2.2.2

theorem two_positive_wires_for_the_same_seat_have_the_same_projected_input536
    {p i w z out other}
    (left : readProjectedSeat536 p i w = some out)
    (right : readProjectedSeat536 p i z = some other)
    (m : Model) (fit : Fits p.old.state.core m) : out = other := by
  have l := projected_seat_reflects_the_two_actual_roster_coordinates536.mp left
  have r := projected_seat_reflects_the_two_actual_roster_coordinates536.mp right
  have bothSeat := Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr l.2.2.2.1).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr r.2.2.2.1))
  have address : out.visibleIndex = other.visibleIndex := l.1.trans r.1.symm
  have lQuery := reconstruct_whole_input_of_a_read_seat536 left
  have rQuery := reconstruct_whole_input_of_a_read_seat536 right
  have la := whole_projected_candidate_keeps_the_actual_requested_arity536 lQuery
  have ra := whole_projected_candidate_keeps_the_actual_requested_arity536 rQuery
  have output : out.queries = other.queries := by
    apply List.ext_getElem?
    intro j
    by_cases within : j < out.queries.length
    · have rWithin : j < other.queries.length := (la.trans ra.symm) ▸ within
      let x := out.queries[j]
      let y := other.queries[j]
      have lx : out.queries[j]? = some x := List.getElem?_eq_getElem within
      have ry : other.queries[j]? = some y := List.getElem?_eq_getElem rWithin
      obtain ⟨lc,_,lo,one⟩ := each_projected_input_is_at_its_own_argument_position536 lQuery j lx
      obtain ⟨rc,_,ro,two⟩ := each_projected_input_is_at_its_own_argument_position536 rQuery j ry
      have same : (lc.wire i).argumentOrdinal = (rc.wire i).argumentOrdinal := lo.trans ro.symm
      have code := (same_original_projected_head_is_stable_under_alternate_fitted_origin_receipts
        (w:=lc.wire i) (z:=rc.wire i) rfl same
        (the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr one)
        (the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr two) m fit).2
      exact lx.trans ((congrArg some code).trans ry.symm)
    · have notOther : ¬ j < other.queries.length := by
        rwa [ra.trans la.symm]
      rw [List.getElem?_eq_none (Nat.le_of_not_gt within),
        List.getElem?_eq_none (Nat.le_of_not_gt notOther)]
  have raw := congrArg Prod.fst bothSeat
  have decl := congrArg Prod.snd bothSeat
  cases out
  cases other
  congr

theorem two_complete_original_projection_wires_have_the_same_observed_roster536
    {p ws zs out alt} (l : readProjectedRoster536 p ws = some out)
    (r : readProjectedRoster536 p zs = some alt)
    (m : Model) (fit : Fits p.old.state.core m) : out = alt := by
  obtain ⟨wl,ol⟩ := successful_projection_preserves_the_entire_visible_roster_length536 l
  obtain ⟨zl,al⟩ := successful_projection_preserves_the_entire_visible_roster_length536 r
  apply List.ext_getElem?
  intro j
  by_cases inside : j < (visible485 p).length
  · let i : Fin (visible485 p).length := ⟨j,inside⟩
    have wlt : j < ws.length := wl.symm ▸ inside
    have zlt : j < zs.length := zl.symm ▸ inside
    have olt : j < out.length := ol.symm ▸ inside
    have altlt : j < alt.length := al.symm ▸ inside
    have w : ws[j]? = some ws[j] := List.getElem?_eq_getElem wlt
    have z : zs[j]? = some zs[j] := List.getElem?_eq_getElem zlt
    have o : out[j]? = some out[j] := List.getElem?_eq_getElem olt
    have a : alt[j]? = some alt[j] := List.getElem?_eq_getElem altlt
    have lq := every_projected_roster_row_points_to_its_actual_uncompressed_source536 l i w o
    have rq := every_projected_roster_row_points_to_its_actual_uncompressed_source536 r i z a
    have same := two_positive_wires_for_the_same_seat_have_the_same_projected_input536
      (projected_seat_reflects_the_two_actual_roster_coordinates536.mpr lq)
      (projected_seat_reflects_the_two_actual_roster_coordinates536.mpr rq) m fit
    exact o.trans ((congrArg some same).trans a.symm)
  · rw [List.getElem?_eq_none (by simpa only [ol] using Nat.le_of_not_gt inside),
      List.getElem?_eq_none (by simpa only [al] using Nat.le_of_not_gt inside)]

theorem a_computed_native_roster_agrees_with_any_other_fitted_exact_receipt536
    {p produced chosen other} (automatic : discoverRoster536 p = some produced)
    (replayed : readProjectedRoster536 p chosen = some other)
    (m : Model) (fit : Fits p.old.state.core m) :
    readProjectedRoster536 p produced = some other := by
  obtain ⟨out,actual,_⟩ := the_automatic_roster_cannot_skip_an_original_candidate536 automatic
  have same := two_complete_original_projection_wires_have_the_same_observed_roster536 actual replayed m fit
  exact same ▸ actual

end Yulang.G21OriginalKind535
