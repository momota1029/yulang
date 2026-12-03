import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)
open S1 S1.Frame597 S1.File596

private theorem filterMap_flatMap_compose {α β γ : Type}
    (l : List α) (f : α → List β) (g : β → Option γ) :
    (l.flatMap f).filterMap g = l.flatMap (fun x => (f x).filterMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

private def idsForSourcePosition (len : Nat) (row : Located Stmt × Nat) : List Nat :=
  (parts row.1.value).filterMap fun p =>
    (outputKindFor p.site).map (slotId len row.2)

private theorem reservation_ids_in_physical_order (f : File) :
    (sourceReservations f).map Reservation.id = f.rows.zipIdx.flatMap (idsForSourcePosition f.rows.length) := by
  rw [←reservations_match_reference_in_full_source_order]
  simp only [expectedRawOrder,emitOrigins,List.filterMap_map,filterMap_flatMap_compose,
    List.map_flatMap,List.map_filterMap]
  congr 1
  funext x
  obtain ⟨r,i⟩ := x
  simp only [idsForSourcePosition,Function.comp_def]
  congr 1
  funext part
  change Option.map Reservation.id (reservationOf f (markOf i r part,rawSpanFor (markOf i r part))) = _
  simp only [reservationOf,Option.map_eq_bind,markOf]
  cases outputKindFor part.site <;> rfl

private theorem idsForSourcePosition_has_no_duplicate (len : Nat) (row : Located Stmt × Nat) :
    (idsForSourcePosition len row).Nodup := by
  obtain ⟨r,i⟩ := row
  cases hv : r.value with
  | enum n t => simp [idsForSourcePosition,parts,hv]
  | recursive r' => simp [idsForSourcePosition,parts,hv]
  | call c => simp [idsForSourcePosition,parts,hv]
  | role d =>
    cases h : d.out <;> simp [idsForSourcePosition,parts,hv,h,outputKindFor]
  | impl d =>
    cases w : d.whereClause <;> cases o : d.output <;>
      simp [idsForSourcePosition,parts,hv,w,o,partsOfWhere,partsOfOutput,outputKindFor,slotId,OutputKind.bit]

private theorem id_from_source_position {len : Nat} {row : Located Stmt × Nat} {x : Nat}
    (mem : x ∈ idsForSourcePosition len row) : ∃ k, x = slotId len row.2 k := by
  obtain ⟨p,_,got⟩ := List.mem_filterMap.mp mem
  cases hk : outputKindFor p.site with
  | none => simp [hk] at got
  | some k => exact ⟨k,by simpa [hk] using got.symm⟩

/-- Not even duplicated identical reservations can survive in the ordered
list for a canonical file. Identical written text in different owners
still has different variable numbers. -/
theorem authored_output_reservation_numbers_are_pairwise_distinct (f : File) :
    ((sourceReservations f).map Reservation.id).Nodup := by
  rw [reservation_ids_in_physical_order]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => idsForSourcePosition_has_no_duplicate _ a,?_⟩
  have distinct : (f.rows.zipIdx).Pairwise (fun x y => x.2 ≠ y.2) := by
    apply (List.pairwise_map (f := Prod.snd)).mp
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  apply distinct.imp
  intro a b ne x hx y hy eq
  obtain ⟨k,rfl⟩ := id_from_source_position hx
  obtain ⟨l,rfl⟩ := id_from_source_position hy
  exact ne (slotId_injective_in_actual_site eq).1

theorem accepted_candidate_reservation_numbers_are_pairwise_distinct
    {b : ByteArray} {q : Nat} {p : Prefix} (good : checkPrefix b q p = true) :
    (p.reservations.map Reservation.id).Nodup := by
  obtain ⟨f,_,_,_,_,_,order⟩ := lowered_reservations_are_exactly_original_output_rhs_in_order
    (checkPrefix_iff_output_of_the_same_original_bytes.mp good)
  rw [order]
  exact authored_output_reservation_numbers_are_pairwise_distinct f.file

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
