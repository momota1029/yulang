import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalBoundary610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRanges596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596

theorem original_call_span_is_inside_its_exact_authored_row
    {f : File} {q : Nat} {c : Call} {row : SurfaceA1Goal570.Located Stmt}
    (sc : SyntaxScope f) (atRow : f.rows[q]? = some row) (tag : row.value = .call c) :
    row.span.startByte ≤ (c.span row.span).startByte ∧
    (c.span row.span).startByte ≤ (c.span row.span).endByte ∧
    (c.span row.span).endByte = row.span.endByte := by
  obtain ⟨_,_,_,_,stop⟩ := scope_factors_original_row sc atRow
  rw [tag] at stop
  refine ⟨by simp [Call.span,spanAt],by simp [Call.span,spanAt],?_⟩
  simp only [Call.span,spanAt,Stmt.spell,String.utf8ByteSize_append] at stop ⊢
  have appendSize : " = [".utf8ByteSize = " = ".utf8ByteSize + "[".utf8ByteSize := rfl
  omega

theorem later_accepted_original_call_has_strictly_later_report_start
    {f : File} {q q' : Nat} {c c' : Call} {r r' : Report} {w w' : I116.FileWire}
    (sc : SyntaxScope f) (a : CallAt f q c) (a' : CallAt f q' c') (before : q < q')
    (ok : I116.checkOriginalFile runner f q r w = true)
    (ok' : I116.checkOriginalFile runner f q' r' w' = true) :
    r.call.startByte < r'.call.startByte := by
  obtain ⟨p,_,⟨_,s,v,_,rpt,_,_⟩,_⟩ := (scoped_canonical_original_file_checker_holds.1 f q c r w sc a).mp ok
  obtain ⟨p',_,⟨_,s',v',_,rpt',_,_⟩,_⟩ := (scoped_canonical_original_file_checker_holds.1 f q' c' r' w' sc a').mp ok'
  obtain ⟨row,atRow,rc⟩ := rpt.2.2.1
  obtain ⟨row',atLater,rc'⟩ := rpt'.2.2.1
  obtain ⟨orig,origAt,origTag⟩ := original_call_has_its_written_anchor a
  obtain ⟨orig',origAt',origTag'⟩ := original_call_has_its_written_anchor a'
  have e := Option.some.inj (origAt.symm.trans atRow)
  have e' := Option.some.inj (origAt'.symm.trans atLater)
  subst orig
  subst orig'
  obtain ⟨_,lo,hi⟩ := original_call_span_is_inside_its_exact_authored_row sc atRow origTag
  obtain ⟨lo',_,_⟩ := original_call_span_is_inside_its_exact_authored_row sc atLater origTag'
  have ordered : readPositions 0 f.rows = true := by
    unfold SyntaxScope scopeCheck rowsRead at sc
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sc).1).2
  have gap := increasing_owners_disjoint_original_ranges ordered before atRow atLater
  rw [rc,rc']
  omega

/-- The old report remains invalid at a distinct occurrence even if
one recomputes the new wire; equal-looking types and bodies do not
make the original byte anchor portable. -/
theorem one_report_cannot_replay_at_a_distinct_original_occurrence
    {f : File} {q q' : Nat} {c c' : Call} {r : Report} {w w' : I116.FileWire}
    (sc : SyntaxScope f) (a : CallAt f q c) (a' : CallAt f q' c') (different : q ≠ q')
    (ok : I116.checkOriginalFile runner f q r w = true) :
    I116.checkOriginalFile runner f q' r w' = false := by
  cases other : I116.checkOriginalFile runner f q' r w' with
  | false => rfl
  | true =>
    rcases Nat.lt_or_gt_of_ne different with h | h
    · exact False.elim (Nat.lt_irrefl _ (later_accepted_original_call_has_strictly_later_report_start sc a a' h ok other))
    · exact False.elim (Nat.lt_irrefl _ (later_accepted_original_call_has_strictly_later_report_start sc a' a h other ok))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
