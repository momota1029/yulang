import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalBoundary610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609 PostOutput

theorem no_source_positive_outcome_forces_no_canonical_pair
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (notPositive : ∀ s a, ¬ I116.SourceAccepts f c s a) :
    pairFromTickets b f q = none := by
  cases run : pairFromTickets b f q with
  | none => rfl
  | some pair =>
    obtain ⟨r,w⟩ := pair
    obtain ⟨s,a,h⟩ := a_returned_pair_requires_a_source_positive_original_ticket auth call run
    exact False.elim (notPositive s a h)

theorem original_bytes_with_late_output_mismatch_refuse_every_claim
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Pick} {x y : String}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (h : I116.sourceOutcome f c = .outputMismatch s x y) (r : Report) (w : I116.FileWire) :
    checkOriginalBytes b q r w = false := by
  cases run : checkOriginalBytes b q r w with
  | false => rfl
  | true =>
    obtain ⟨_,_,⟨_,s',a,ok,_,_,_⟩,_⟩ :=
      (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mp run
    change I116.sourceOutcome f c = .accepted s' a at ok
    rw [h] at ok
    contradiction

theorem same_original_entry_rejects_any_changed_report_or_wire
    {f : File} {q : Nat} {c : Call} {r r' : Report} {w w' : I116.FileWire}
    (sc : SyntaxScope f) (call : CallAt f q c)
    (genuine : I116.checkOriginalFile runner f q r w = true)
    (different : r' ≠ r ∨ w' ≠ w) :
    I116.checkOriginalFile runner f q r' w' = false := by
  rw [original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call] at genuine ⊢
  cases other : checkOriginalBytes f.text.toByteArray q r' w' with
  | false => rfl
  | true =>
    obtain ⟨report,wire⟩ := the_bytes_entry_can_never_accept_two_distinct_pairs other genuine
    rcases different with h | h
    · exact False.elim (h report)
    · exact False.elim (h wire)

theorem any_different_write_reservations_are_rejected_even_with_the_same_authored_steps
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket}
    {r : Report} {w : I116.FileWire} (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkChildlessTicket b q t = true)
    (different : w.core.writePlaces ≠ (wireOfChildlessTicket f c t).core.writePlaces) :
    checkOriginalBytes b q r w = false := by
  cases run : checkOriginalBytes b q r w with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,physical⟩ := (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mp run
    exact False.elim (a_different_childless_wire_cannot_be_original_physical_evidence auth call checked different physical)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
