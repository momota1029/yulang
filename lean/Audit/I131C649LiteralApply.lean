import Audit.I131C649LiteralPack

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

private theorem canonical_pack_envelope649 (p : PackedEntry) (f : Source2)
    {q : Nat} {pr : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti f.emit.toUTF8 q f) (auth : RawAuthored635 f pr x l r)
    (same : p.emit.toUTF8 = f.emit.toUTF8)
    (view : p.staticBlocks.map PackedBlock.text = p.blocks.map PackedBlock.text) :
    StaticScopeWritten p := by
  unfold StaticScopeWritten
  rw [view]
  change ∃ g, (match readUpperDoc p.emit.toUTF8 with
     | some upper => decodeTrial upper.preludeOnlyText.toUTF8
     | none => decodeTrial p.emit.toUTF8) = some g ∧ WrittenDecls635 g
  rw [same,old_canonical_forms_are_not_upper can]
  have h := written_decoder635 can auth
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ds⟩ := auth
  exact ⟨f,h,ds⟩

private theorem canon_pack_emit649 (p : PackedEntry) (f : Source2) (h : RolePartition648 p f) :
    p.emit.toUTF8 = f.emit.toUTF8 ∧ p.blocks.length = f.consumerRow := by
  have size := congrArg List.length h
  refine ⟨?_,?_⟩
  · simp [PackedEntry.emit,Source2.emit,RolePartition648] at h ⊢
    rw [h]
  · simpa [Source2.consumerRow,Source2.recRow] using size

theorem nested_projection_complete649 : EntryProjectionWritten nestedFiles648 authoredSite648 nestedPacked649 := by
  obtain ⟨same,_⟩ := canon_pack_emit649 _ _ nested_packed_text649
  exact ⟨_,(direct_entry_exact _ _ _).mp nested_loaded649,(pack_entry_exact _ _ _).mp nested_packed_result649,
      canonical_pack_envelope649 _ _ nested_old_written648.1.1 nested_old_written648.1.2.2 same
        nested_same_views649⟩

theorem nested_literal_complete649 :
    ∃ r w out, AnswerWritten646 nestedPacked649.emit.toUTF8 nestedPacked649.blocks.length nestedSource648 r w ∧
      TracedAnswerWritten nestedFiles648 nestedPacked649 r w out ∧
      checkPilot648 nestedFiles648 authoredSite648 out = true := by
  obtain ⟨same,num⟩ := canon_pack_emit649 _ _ nested_packed_text649
  exact apply_nested_prepared648 scoped_known_direct_visibility_holds649 _ ((prepare_entry_exact _ _ _).mpr nested_projection_complete649) same num

theorem direct_projection_complete649 : EntryProjectionWritten directFiles648 authoredSite648 directPacked649 := by
  obtain ⟨same,_⟩ := canon_pack_emit649 _ _ direct_packed_text649
  exact ⟨_,(direct_entry_exact _ _ _).mp direct_loaded649,(pack_entry_exact _ _ _).mp direct_packed_result649,
      canonical_pack_envelope649 _ _ direct_old_written648.1.1 direct_old_written648.1.2.2 same
        direct_same_views649⟩

theorem direct_literal_complete649 :
    ∃ r w out, AnswerWritten646 directPacked649.emit.toUTF8 directPacked649.blocks.length directSource648 r w ∧
      TracedAnswerWritten directFiles648 directPacked649 r w out ∧
      checkPilot648 directFiles648 authoredSite648 out = true := by
  obtain ⟨same,num⟩ := canon_pack_emit649 _ _ direct_packed_text649
  exact apply_direct_prepared648 scoped_known_direct_visibility_holds649 _ ((prepare_entry_exact _ _ _).mpr direct_projection_complete649) same num

/-- For one original file in a fixed bundle, the frozen pilot scopes
exactly the terminal authored occurrence; equal ordinals across files
remain distinct and are not equated by this theorem. -/
theorem same_entry_row_unique649 {files : List OriginalFile}
    {a b : OriginalOccurrence} {p p' : PackedEntry} (same : a.path = b.path)
    (ha : EntryProjectionWritten files a p) (hb : EntryProjectionWritten files b p') :
    a.row = b.row := by
  obtain ⟨ea,ra,⟨sa,rowsA,hA,_⟩,_⟩ := ha
  obtain ⟨eb,rb,⟨sb,rowsB,hB,_⟩,_⟩ := hb
  have da := (direct_entry_exact _ _ _).mpr ra
  have db := (direct_entry_exact _ _ _).mpr rb
  rw [same] at da
  have e := Option.some.inj (da.symm.trans db)
  subst eb
  have eq := Option.some.inj (((scope_rows_exact _ _).mpr rowsA).symm.trans
    ((scope_rows_exact _ _).mpr rowsB))
  subst sb
  obtain ⟨_,_,_,qa,_⟩ := hA
  obtain ⟨_,_,_,qb,_⟩ := hB
  exact qa.trans qb.symm

theorem nested_wrong_ordinal_rejected649 (out : Pilot648) (n : Nat) (hne : n ≠ 16) :
    checkPilot648 nestedFiles648 ⟨"entry.yu",n⟩ out = false := by
  cases hb : checkPilot648 nestedFiles648 ⟨"entry.yu",n⟩ out
  · rfl
  · obtain ⟨p,_,_,_,h,_⟩ := (scoped_known_direct_visibility_holds649 _ _).2 out hb
    exact False.elim (hne (same_entry_row_unique649 (a := ⟨"entry.yu",n⟩) (b := authoredSite648) rfl h nested_projection_complete649))

#print axioms nested_literal_complete649
#print axioms direct_literal_complete649
#print axioms nested_wrong_ordinal_rejected649

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
