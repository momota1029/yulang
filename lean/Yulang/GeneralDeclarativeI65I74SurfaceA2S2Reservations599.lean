import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Readback599

/-! Exact lookup of S2 source reservations. No dynamic application or
post-selection record is allocated by this read. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open S1 S1.File596 S1.Frame597

def readReservation (p : Prefix) (owner : Nat) (k : OutputKind) : Option Reservation :=
  p.reservations.find? fun r => decide (r.source = owner ∧ r.kind = k)

private theorem find_reservation_predicates {p : Prefix} {i : Nat} {k : OutputKind}
    {r : Reservation} (h : readReservation p i k = some r) :
    r ∈ p.reservations ∧ r.source = i ∧ r.kind = k := by
  have place := List.mem_of_find?_eq_some h
  have keys := List.find?_some h
  exact ⟨place,of_decide_eq_true keys⟩

private theorem exact_slot_key_has_only_one_reservation {f : File} {q : Nat} {c : Call}
    {p : Prefix} (ex : ExactPrefix f q c p)
    {r s : Reservation} (hr : r ∈ p.reservations) (hs : s ∈ p.reservations)
    (sameOwner : r.source = s.source) (sameKind : r.kind = s.kind) : r = s := by
  rw [ex.2.2.2.2.2.2.2.2.1] at hr hs
  have rnum := (reference_reservation_has_real_origin_and_exact_number hr).2.2.2.2.1
  have snum := (reference_reservation_has_real_origin_and_exact_number hs).2.2.2.2.1
  exact reference_reservation_number_determines_its_entire_physical_receipt hr hs
    (by rw [rnum,snum,sameOwner,sameKind])

theorem every_written_output_rhs_has_one_exact_source_reservation
    {f : File} {q : Nat} {c : Call} {p : Prefix} (ex : ExactPrefix f q c p)
    {m : Mark} {k : OutputKind} (authored : SourceOrigin f m) (site : m.site = k.site) :
    let r : Reservation := ⟨m.owner,I116.priorImplCount f m.owner,k,
      slotId f.rows.length m.owner k,m,rawSpanFor m⟩
    r ∈ p.reservations ∧ readReservation p m.owner k = some r ∧
      ∀ x ∈ p.reservations, x.source = m.owner → x.kind = k → x = r := by
  let r : Reservation := ⟨m.owner,I116.priorImplCount f m.owner,k,
      slotId f.rows.length m.owner k,m,rawSpanFor m⟩
  have rawIn : (m,rawSpanFor m) ∈ expectedRawOrder f :=
    List.mem_map.mpr ⟨m,(emit_origins_membership_iff f m).mpr authored,rfl⟩
  have slotIn : r ∈ p.reservations := by
    rw [ex.2.2.2.2.2.2.2.2.1,←reservations_match_reference_in_full_source_order]
    exact List.mem_filterMap.mpr ⟨(m,rawSpanFor m),rawIn,reservation_eq_of_kind_and_child site⟩
  have unique (x : Reservation) (h : x ∈ p.reservations)
      (owner : x.source = m.owner) (kind : x.kind = k) : x = r :=
    exact_slot_key_has_only_one_reservation ex h slotIn owner kind
  change r ∈ p.reservations ∧ readReservation p m.owner k = some r ∧ _
  refine ⟨slotIn,?_,unique⟩
  cases h : readReservation p m.owner k with
  | none =>
    have none := List.find?_eq_none.mp h
    exact False.elim (none r slotIn (by simp [r]))
  | some x =>
    obtain ⟨mem,owner,kind⟩ := find_reservation_predicates h
    exact congrArg some (unique x mem owner kind)

theorem original_checked_slot_exists_exactly_for_an_authored_rhs_of_that_kind
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c) (hit : checkPrefix b q p = true)
    (owner : Nat) (k : OutputKind) :
    (∃ r, readReservation p owner k = some r) ↔
      ∃ m : Mark, SourceOrigin f m ∧ m.owner = owner ∧ m.site = k.site := by
  have ex := (original_check_iff_independent_exact_prefix auth call).mp hit
  constructor
  · rintro ⟨r,look⟩
    obtain ⟨mem,owners,kinds⟩ := find_reservation_predicates look
    rw [ex.2.2.2.2.2.2.2.2.1] at mem
    obtain ⟨src,own,tag,_,_,_⟩ := reference_reservation_has_real_origin_and_exact_number mem
    exact ⟨r.mark,src,own.symm.trans owners,tag.trans (congrArg OutputKind.site kinds)⟩
  · rintro ⟨m,src,same,tag⟩
    obtain ⟨_,got,_⟩ := every_written_output_rhs_has_one_exact_source_reservation ex src tag
    exact ⟨_,same ▸ got⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
