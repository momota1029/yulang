import LegacySpan669
import AdmissionReason669

namespace Dots.I137.C669
open Archived651 Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

theorem old_exact_name_reader_accepts_contextual_pair :
    Archived651.parseArg "if else" = some (.direct "if" "else") := by cbv

theorem old_check_is_blind_to_bytes_outside_supplied_window
    (path : String) (original other : ByteArray) (first second : FileSite)
    (p : first.path = path) (q : second.path = path)
    (v : first.lo < first.hi ∧ first.hi ≤ original.size)
    (w : second.lo < second.hi ∧ second.hi ≤ other.size)
    (same : original.extract first.lo first.hi = other.extract second.lo second.hi) :
    Archived651.readOccurrence [⟨path,original⟩] first =
      Archived651.readOccurrence [⟨path,other⟩] second := by
  simp [Archived651.readOccurrence,p,q,v.1,v.2,w.1,w.2,same]

theorem two_distinct_sources_can_share_old_span_verdict :
    let clean := "my answer = (wind released).auditRender (if else)".toUTF8
    let other := "/*\nmy answer = (wind released).auditRender (if else)".toUTF8
    Archived651.readOccurrence [⟨"entry.yu",clean⟩] ⟨"entry.yu",21,0,clean.size⟩ = true ∧
      Archived651.readOccurrence [⟨"entry.yu",other⟩] ⟨"entry.yu",21,3,other.size⟩ = true := by cbv

/-- For the modeled entries, a uniquely selected original which fails the
independent byte grammar cannot be rescued by any other acquired witness. -/
theorem original_spelling_rejection_is_final
    (old : List Dots.I137.C668.OriginalPayload → Dots.I137.C668.OccurrenceQuery →
      Option (Reply Successful Fault))
    (fetch : List Dots.I137.C668.OriginalPayload → Dots.I137.C668.OccurrenceQuery →
      Option Dots.I137.C668.Acquired)
    (files : List Dots.I137.C668.OriginalPayload) (q : Dots.I137.C668.OccurrenceQuery)
    (raw : Bytes) (original : Dots.I137.C668.OriginalUnique files q.file raw)
    (reject : fullCall raw = none) (fs : List Fault)
    [DecidableEq Successful] [DecidableEq Fault] :
    guardedFullReply old fetch files q ≠ some (.diagnostic fs) ∧
    submitFull old fetch files q (.diagnostic fs) = false := by
  have absent : ¬ CertifiedFullRun fetch files q := by
    rintro ⟨_,_,_,_,_,raw',_,_,orig',_,written,_,_⟩
    have p := (Dots.I137.C668.unique_original_iff _ _ _).mpr original
    have w := (Dots.I137.C668.unique_original_iff _ _ _).mpr orig'
    have eq : raw = raw' := Option.some.inj (p.symm.trans w)
    have z := (full_call_exact _ _).mpr written
    simp [← eq,reject] at z
  exact ⟨fun e => absent ((full_diagnostic_exact _ _ _ _ _).mp e).2.2,
     Bool.eq_false_iff.mpr (fun e => absent ((full_submission_diagnostic_exact _ _ _ _ _).mp e).2.2)⟩

#print axioms old_exact_name_reader_accepts_contextual_pair
#print axioms old_check_is_blind_to_bytes_outside_supplied_window
#print axioms two_distinct_sources_can_share_old_span_verdict
#print axioms original_spelling_rejection_is_final

end Dots.I137.C669
