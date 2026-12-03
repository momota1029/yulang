import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Goal598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span receiverType itemType returned rhsType)
open S1 S1.Frame597

theorem slotId_injective_in_actual_site {len i j : Nat} {k l : OutputKind}
    (eq : slotId len i k = slotId len j l) : i = j ∧ k = l := by
  cases k <;> cases l <;> simp only [slotId,OutputKind.bit] at eq <;>
    first | exact ⟨by omega,rfl⟩ | omega

theorem reserve_never_reuses_any_old_row_position {len i j : Nat} {k : OutputKind}
    (small : j < len) :
    slotId len i k ≠ returned j ∧ slotId len i k ≠ rhsType j ∧
    slotId len i k ≠ receiverType j ∧ slotId len i k ≠ itemType j := by
  cases k <;> simp only [slotId,OutputKind.bit,returned,rhsType,receiverType,itemType] <;>
    omega

theorem call_at_bounds_original_ordinal {f : File} {q : Nat} {c : Call}
    (hc : CallAt f q c) : q < f.rows.length := by
  unfold CallAt atStmt at hc
  cases h : f.rows[q]? with
  | none => simp [h] at hc
  | some s => exact (List.getElem?_eq_some_iff.mp h).1

theorem original_slot_is_new_for_call_and_all_written_recursive_binders
    {f : File} {q : Nat} {c : Call} (hc : CallAt f q c) (i : Nat) (k : OutputKind) :
    notOldInputSlot f q (slotId f.rows.length i k) := by
  have safe := reserve_never_reuses_any_old_row_position (i := i) (k := k)
    (call_at_bounds_original_ordinal hc)
  refine ⟨safe.2.2.1,safe.2.2.2,?_⟩
  rintro j r ⟨s,d,loc,_,_⟩
  have old := reserve_never_reuses_any_old_row_position (i := i) (k := k)
    (List.getElem?_eq_some_iff.mp loc).1
  exact ⟨old.1,old.2.1⟩

theorem reservation_eq_of_kind_and_child {f : File} {m : Mark} {raw : Span}
    {k : OutputKind} (h : m.site = k.site) :
    reservationOf f (m,raw) =
      some ⟨m.owner,I116.priorImplCount f m.owner,k,slotId f.rows.length m.owner k,m,raw⟩ := by
  cases k <;> simp [reservationOf,outputKindFor,h,OutputKind.site]

theorem reservations_match_reference_in_full_source_order (f : File) :
    (expectedRawOrder f).filterMap (reservationOf f) = sourceReservations f := by
  unfold sourceReservations
  congr 1
  funext kid
  rcases kid with ⟨m,raw⟩
  cases h : m.site <;> simp [reservationOf,outputKindFor,h,slotId,OutputKind.bit]

theorem reference_reservation_has_real_origin_and_exact_number {f : File} {r : Reservation}
    (hit : r ∈ sourceReservations f) :
    SourceOrigin f r.mark ∧ r.source = r.mark.owner ∧ r.mark.site = r.kind.site ∧
    r.raw = rawSpanFor r.mark ∧ r.id = slotId f.rows.length r.source r.kind ∧
    r.implOrdinal = I116.priorImplCount f r.source := by
  rw [←reservations_match_reference_in_full_source_order] at hit
  obtain ⟨⟨m,raw⟩,mem,get⟩ := List.mem_filterMap.mp hit
  have ⟨src,rb⟩ := member_of_exact_children_is_source mem
  cases hs : m.site <;> simp [reservationOf,outputKindFor,hs] at get
  all_goals
    subst r
    exact ⟨src,rfl,hs,rb,rfl,rfl⟩

theorem reference_reservations_separate_actual_source_keys {f : File} {x y : Reservation}
    (hx : x ∈ sourceReservations f) (hy : y ∈ sourceReservations f) (same : x.id = y.id) :
    x.source = y.source ∧ x.kind = y.kind := by
  have xx := (reference_reservation_has_real_origin_and_exact_number hx).2.2.2.2.1
  have yy := (reference_reservation_has_real_origin_and_exact_number hy).2.2.2.2.1
  exact slotId_injective_in_actual_site (xx.symm.trans (same.trans yy))

theorem reference_reservation_number_determines_its_entire_physical_receipt
    {f : File} {x y : Reservation}
    (hx : x ∈ sourceReservations f) (hy : y ∈ sourceReservations f) (same : x.id = y.id) :
    x = y := by
  obtain ⟨source,kind⟩ := reference_reservations_separate_actual_source_keys hx hy same
  obtain ⟨ox,sx,kx,rx,_,ix⟩ := reference_reservation_has_real_origin_and_exact_number hx
  obtain ⟨oy,sy,ky,ry,_,iy⟩ := reference_reservation_has_real_origin_and_exact_number hy
  have marks : x.mark = y.mark := origins_unique_at_owner_and_site ox oy
    (sx.symm.trans (source.trans sy)) (kx.trans ((congrArg OutputKind.site kind).trans ky.symm))
  have raws : x.raw = y.raw := rx.trans ((congrArg rawSpanFor marks).trans ry.symm)
  have ord : x.implOrdinal = y.implOrdinal := ix.trans
    ((congrArg (I116.priorImplCount f) source).trans iy.symm)
  cases x; cases y
  simp_all

theorem reference_reservations_never_use_old_input_and_match_written_site {f : File}
    {q : Nat} {c : Call} (hc : CallAt f q c) {r : Reservation}
    (hr : r ∈ sourceReservations f) :
    notOldInputSlot f q r.id ∧ SourceOrigin f r.mark ∧ r.mark.site = r.kind.site ∧
    r.source = r.mark.owner ∧ r.raw = rawSpanFor r.mark := by
  obtain ⟨src,own,tag,raw,id,_⟩ := reference_reservation_has_real_origin_and_exact_number hr
  exact ⟨id.symm ▸ original_slot_is_new_for_call_and_all_written_recursive_binders hc r.source r.kind,
    src,tag,own,raw⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
