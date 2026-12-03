import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalTicket610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609 PostOutput

theorem a_recomputed_pair_has_exact_fitted_physical_evidence
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Packet} {r : Report} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (lower : lowerOriginalPacket b q = some p) (run : pairFromTickets b f q = some (r,w)) :
    ExactPhysicalFileEvidence b f q c p r w := by
  obtain ⟨s,a,pos⟩ := a_returned_pair_requires_a_source_positive_original_ticket auth call run
  obtain ⟨pp,rr,ww,lp,old,_,_,_,physical⟩ :=
    every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth call pos
  have pEq := Option.some.inj (lp.symm.trans lower)
  subst pp
  have exact : ExactPhysicalFileEvidence b f q c p rr ww := ⟨old,physical⟩
  have picked := physical_file_evidence_recomputes_the_exact_report_and_wire auth call exact
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (picked.symm.trans run))
  exact exact

theorem check_original_bytes_iff_exact_fitted_physical_evidence
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    checkOriginalBytes b q r w = true ↔
      ∃ p, lowerOriginalPacket b q = some p ∧ ExactPhysicalFileEvidence b f q c p r w := by
  cases lower : lowerOriginalPacket b q with
  | none => simp [checkOriginalBytes,lower]
  | some p =>
    obtain ⟨_,_,_,_,_,source,_,_⟩ := successful_original_packet_has_the_exact_live_prewrite_context auth call lower
    have same := source.1
    simp only [checkOriginalBytes,lower,same,decide_eq_true_eq]
    constructor
    · intro run
      exact ⟨p,rfl,a_recomputed_pair_has_exact_fitted_physical_evidence auth call lower run⟩
    · rintro ⟨pp,h,exact⟩
      have e := Option.some.inj h
      subst pp
      exact physical_file_evidence_recomputes_the_exact_report_and_wire auth call exact

theorem original_file_runner_is_exactly_the_same_bytes_and_occurrence
    {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (sc : SyntaxScope f) (call : CallAt f q c) :
    I116.checkOriginalFile runner f q r w = checkOriginalBytes f.text.toByteArray q r w := by
  unfold I116.checkOriginalFile runner checkOriginalBytes
  cases lower : lowerOriginalPacket f.text.toByteArray q with
  | none => simp [lower]
  | some p =>
    obtain ⟨_,_,_,_,_,source,_,_⟩ :=
      successful_original_packet_has_the_exact_live_prewrite_context (authored_scope_has_exact_range sc) call lower
    simp [lower,source.1,source.2.1]

/-- This is deliberately narrower than the frozen arbitrary-wire I116
goal: actual physical post-write reservations are an explicit clause. -/
def ScopedCanonicalOriginalFile610 : Prop :=
  (∀ f q c r w, SyntaxScope f → CallAt f q c →
    (I116.checkOriginalFile runner f q r w = true ↔
      ∃ p, runner.lower f q = some p ∧ ExactPhysicalFileEvidence f.text.toByteArray f q c p r w)) ∧
  ∀ f q c s a, SyntaxScope f → CallAt f q c → I116.SourceAccepts f c s a →
    ∃ p r w, runner.lower f q = some p ∧ ExactPhysicalFileEvidence f.text.toByteArray f q c p r w ∧
      I116.ExactAuthoredReport f q c s a r ∧ I116.ExactAuthoredWire f q c s a w ∧
      ReadsPostWrites f q p a w.core ∧ I116.checkOriginalFile runner f q r w = true

theorem scoped_canonical_original_file_checker_holds : ScopedCanonicalOriginalFile610 := by
  constructor
  · intro f q c r w sc call
    rw [original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call]
    exact check_original_bytes_iff_exact_fitted_physical_evidence (authored_scope_has_exact_range sc) call
  · intro f q c s a sc call pos
    have auth := authored_scope_has_exact_range sc
    obtain ⟨p,r,w,lower,ev,rpt,wire,fit,physical⟩ :=
      every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth call pos
    refine ⟨p,r,w,lower,⟨ev,physical⟩,rpt,wire,fit,?_⟩
    rw [original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call]
    exact (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mpr
      ⟨p,lower,ev,physical⟩

theorem the_bytes_entry_can_never_accept_two_distinct_pairs {b : ByteArray} {q : Nat}
    {r r' : Report} {w w' : I116.FileWire}
    (left : checkOriginalBytes b q r w = true) (right : checkOriginalBytes b q r' w' = true) :
    r = r' ∧ w = w' := by
  cases lower : lowerOriginalPacket b q with
  | none => simp [checkOriginalBytes,lower] at left
  | some p =>
    have a : pairFromTickets b p.original q = some (r,w) := by simpa [checkOriginalBytes,lower] using left
    have a' : pairFromTickets b p.original q = some (r',w') := by simpa [checkOriginalBytes,lower] using right
    exact Prod.mk.inj (Option.some.inj (a.symm.trans a'))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
