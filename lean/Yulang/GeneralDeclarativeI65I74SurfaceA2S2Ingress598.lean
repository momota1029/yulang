import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Slots598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open S1 S1.File596 S1.Frame597

theorem lowerOriginal_iff_exact_original_ingress {b : ByteArray} {q : Nat} {r : Prefix} :
    lowerOriginal b q = some r ↔
    ∃ (p : LexicalTransfer) (s : Located Stmt) (c : Call),
      recoverLexicalTransfer b = some p ∧ p.file.rows[q]? = some s ∧
      s.value = .call c ∧ r = makePrefix p q s c := by
  constructor
  · intro h
    cases hp : recoverLexicalTransfer b with
    | none => simp [lowerOriginal,hp] at h
    | some p =>
      cases hs : p.file.rows[q]? with
      | none => simp [lowerOriginal,hp,hs] at h
      | some s =>
        cases hc : s.value <;> simp [lowerOriginal,hp,hs,hc] at h
        exact ⟨p,s,_,rfl,hs,hc,h.symm⟩
  · rintro ⟨p,s,c,hp,hs,hc,rfl⟩
    simp [lowerOriginal,hp,hs,hc]

theorem checkPrefix_iff_output_of_the_same_original_bytes {b : ByteArray} {q : Nat} {r : Prefix} :
    checkPrefix b q r = true ↔ lowerOriginal b q = some r := by
  unfold checkPrefix
  cases h : lowerOriginal b q <;> simp

theorem lowerOriginal_rejects_a_noncall_or_absent_ordinal {b : ByteArray} {f : File} {q : Nat}
    (auth : AuthoredFile b f) (noCall : ∀ c, ¬CallAt f q c) :
    lowerOriginal b q = none := by
  cases h : lowerOriginal b q with
  | none => rfl
  | some p =>
    obtain ⟨t,row,c,lex,loc,tag,_⟩ := lowerOriginal_iff_exact_original_ingress.mp h
    have same := (authoredAssociatedDecoderComplete auth).symm.trans
      (authoredAssociatedDecoderComplete (recoverLexicalTransfer_iff_original_reference.mp lex).1)
    have fEq : f = t.file := Option.some.inj same
    subst f
    exfalso
    exact noCall c (by simp [CallAt,atStmt,loc,tag])

theorem lowered_reservations_are_exactly_original_output_rhs_in_order {b : ByteArray} {q : Nat}
    {r : Prefix} (hit : lowerOriginal b q = some r) :
    ∃ (p : LexicalTransfer) (s : Located Stmt) (c : Call),
      recoverLexicalTransfer b = some p ∧ p.file.rows[q]? = some s ∧
      s.value = .call c ∧ r.reservations = sourceReservations p.file := by
  obtain ⟨p,s,c,lex,loc,isCall,rfl⟩ := lowerOriginal_iff_exact_original_ingress.mp hit
  refine ⟨p,s,c,lex,loc,isCall,?_⟩
  change p.children.filterMap (reservationOf p.file) = _
  rw [(recoverLexicalTransfer_iff_original_reference.mp lex).2.2]
  exact reservations_match_reference_in_full_source_order p.file

theorem every_lowered_reservation_reads_a_real_slice_of_its_own_original_owner
    {b : ByteArray} {q : Nat} {r : Prefix} (hit : lowerOriginal b q = some r)
    {res : Reservation} (mem : res ∈ r.reservations) :
    ∃ (p : LexicalTransfer) (head : Frame),
      recoverLexicalTransfer b = some p ∧ head.span = res.mark.ownerSpan ∧
      p.owners[res.source]? = some head ∧
      head.span.startByte ≤ res.raw.startByte ∧ res.raw.startByte ≤ res.raw.endByte ∧
      res.raw.endByte ≤ head.span.endByte ∧
      head.raw.toByteArray.extract (res.raw.startByte-head.span.startByte)
        (res.raw.endByte-head.span.startByte) = (rawSpelling res.mark).toByteArray := by
  obtain ⟨p,_,_,lex,_,_,order⟩ := lowered_reservations_are_exactly_original_output_rhs_in_order hit
  rw [order] at mem
  obtain ⟨origin,source,_,raw,_,_⟩ := reference_reservation_has_real_origin_and_exact_number mem
  have verify := syntax_transfer_can_be_checked_again_without_any_supplied_file lex
  have kid : (res.mark,res.raw) ∈ p.children := by
    rw [raw,(recoverLexicalTransfer_iff_original_reference.mp lex).2.2]
    apply List.mem_map.mpr
    exact ⟨res.mark,(emit_origins_membership_iff p.file res.mark).mpr origin,rfl⟩
  obtain ⟨head,loc,span,lo,ok,hi,read⟩ := certified_child_rebases_to_its_independent_owner_slice verify kid
  exact ⟨p,head,lex,span,source.symm ▸ loc,lo,ok,hi,read⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
