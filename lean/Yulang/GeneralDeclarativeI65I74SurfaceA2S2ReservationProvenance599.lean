import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Reservations599
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameChain597

/-! The accepted S2 slot leads back to the genuine S1 CST ancestry
and original bytes without taking a raw tape from the caller. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open S1 S1.Frame597

private theorem checked_reservation_read_from_exact_original_cst
    {b : ByteArray} {q i : Nat} {p : Prefix} {k : OutputKind} {r : Reservation}
    (checked : checkPrefix b q p = true) (look : readReservation p i k = some r) :
    ∃ t : LexicalTransfer, recoverLexicalTransfer b = some t ∧
      verifyFramedCst b t.owners t.children = some t.file ∧
      (r.mark,r.raw) ∈ t.children ∧
      SourceOrigin t.file r.mark ∧ r.mark.owner = i ∧ r.mark.site = k.site := by
  have lowered := checkPrefix_iff_output_of_the_same_original_bytes.mp checked
  obtain ⟨t,s,c,lex,_,_,order⟩ := lowered_reservations_are_exactly_original_output_rhs_in_order lowered
  have mem : r ∈ p.reservations := List.mem_of_find?_eq_some look
  have keysBool := List.find?_some look
  have keys : r.source = i ∧ r.kind = k := of_decide_eq_true keysBool
  rw [order] at mem
  obtain ⟨source,owner,site,raw,_,_⟩ := reference_reservation_has_real_origin_and_exact_number mem
  have verified := syntax_transfer_can_be_checked_again_without_any_supplied_file lex
  have tape := actual_source_origin_occurs_in_ordered_child_tape verified source
  exact ⟨t,lex,verified,raw.symm ▸ tape,source,owner.symm.trans keys.1,
    site.trans (congrArg OutputKind.site keys.2)⟩

theorem accepted_output_reservation_reads_exact_original_owner_and_rhs_bytes
    {b : ByteArray} {q i : Nat} {p : Prefix} {k : OutputKind} {r : Reservation}
    (checked : checkPrefix b q p = true) (look : readReservation p i k = some r) :
    ∃ (t : LexicalTransfer) (head : Frame),
      recoverLexicalTransfer b = some t ∧ t.owners[i]? = some head ∧ head.span = r.mark.ownerSpan ∧
      r.mark.site = k.site ∧ head.span.startByte ≤ r.raw.startByte ∧ r.raw.startByte ≤ r.raw.endByte ∧
      r.raw.endByte ≤ head.span.endByte ∧
      head.raw.toByteArray.extract (r.raw.startByte-head.span.startByte)
        (r.raw.endByte-head.span.startByte) = (rawSpelling r.mark).toByteArray := by
  obtain ⟨t,lex,verified,tape,_,owner,site⟩ :=
    checked_reservation_read_from_exact_original_cst checked look
  obtain ⟨head,whereAt,span,lo,mid,hi,reads⟩ :=
    certified_child_rebases_to_its_independent_owner_slice verified tape
  exact ⟨t,head,lex,owner ▸ whereAt,span,site,lo,mid,hi,reads⟩

theorem accepted_where_reservation_retains_all_original_ancestry_under_its_own_statement
    {b : ByteArray} {q i : Nat} {p : Prefix} {r : Reservation}
    (checked : checkPrefix b q p = true) (look : readReservation p i .whereResult = some r) :
    ∃ (t : LexicalTransfer) (head : Frame) (arg tail clause : Mark),
      recoverLexicalTransfer b = some t ∧ t.owners[i]? = some head ∧
      WhereChainAt t.owners t.children head r.mark arg tail clause := by
  obtain ⟨t,lex,verified,tape,_,owner,site⟩ :=
    checked_reservation_read_from_exact_original_cst checked look
  obtain ⟨head,arg,tail,clause,chain⟩ :=
    certified_written_where_chain_is_under_one_original_owner verified tape site
  have onHead := (chain.allAt r.mark (List.mem_cons_self ..)).2.2.1
  exact ⟨t,head,arg,tail,clause,lex,owner ▸ onHead,chain⟩

theorem accepted_impl_reservation_is_a_direct_child_of_its_authored_type_declaration
    {b : ByteArray} {q i : Nat} {p : Prefix} {r : Reservation}
    (checked : checkPrefix b q p = true) (look : readReservation p i .implResult = some r) :
    ∃ t : LexicalTransfer, recoverLexicalTransfer b = some t ∧
      (r.mark,r.raw) ∈ t.children ∧ r.mark.owner = i ∧ r.mark.site = .implRhs ∧
      r.mark.parent = .typeDecl := by
  obtain ⟨t,lex,_,tape,source,owner,tag⟩ :=
    checked_reservation_read_from_exact_original_cst checked look
  have kind : r.mark.site = .implRhs := tag
  have parent : r.mark.parent = .typeDecl := by
    rw [original_child_has_its_direct_cst_parent_tag source,kind]
    rfl
  exact ⟨t,lex,tape,owner,kind,parent⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
