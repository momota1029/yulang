import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalIngress610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalOccurrence610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyBoundary610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 Packet609

/-- A bytes-only caller gets the same non-replay property without
supplying a decoded File, well-formedness or either CallAt premise. -/
theorem one_report_cannot_replay_between_distinct_occurrences_in_the_same_original_bytes
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') (genuine : checkOriginalBytes b q r w = true) :
    checkOriginalBytes b q' r w' = false := by
  cases other : checkOriginalBytes b q' r w' with
  | false => rfl
  | true =>
    obtain ⟨f,c,_,auth,call,_,_⟩ :=
      untrusted_original_bytes_iff_recovered_authored_call_and_exact_physical_evidence.mp genuine
    obtain ⟨f',c',_,auth',call',_,_⟩ :=
      untrusted_original_bytes_iff_recovered_authored_call_and_exact_physical_evidence.mp other
    have a := authoredAssociatedDecoderComplete auth
    have a' := authoredAssociatedDecoderComplete auth'
    have same := Option.some.inj (a'.symm.trans a)
    subst f'
    have sc := auth.2.1
    rw [auth.1,←original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call] at genuine
    have refused := one_report_cannot_replay_at_a_distinct_original_occurrence sc call call'
      (w' := w') different genuine
    rw [auth.1,←original_file_runner_is_exactly_the_same_bytes_and_occurrence sc call'] at other
    rw [refused] at other
    contradiction

theorem legacy_file_entry_also_keeps_the_report_bound_to_the_original_occurrence
    {f : File} {q q' : Nat} {c c' : Call} {r : Report} {w w' : I116.FileWire}
    (sc : SyntaxScope f) (a : CallAt f q c) (a' : CallAt f q' c') (different : q ≠ q')
    (ok : I116.checkOriginalFile Legacy.frozenWitnessRunner f q r w = true) :
    I116.checkOriginalFile Legacy.frozenWitnessRunner f q' r w' = false := by
  cases other : I116.checkOriginalFile Legacy.frozenWitnessRunner f q' r w' with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,s,l,positive,rpt,_,_⟩ :=
      (Legacy.frozen_witness_file_entry_recomputes_the_actual_prepared_original sc a).mp ok
    obtain ⟨_,_,_,s',l',positive',rpt',_,_⟩ :=
      (Legacy.frozen_witness_file_entry_recomputes_the_actual_prepared_original sc a').mp other
    have auth := authored_scope_has_exact_range sc
    obtain ⟨p,pair,w0,lower,ev,rpt0,_,_,physical⟩ :=
      every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth a positive
    obtain ⟨p',pair',w1,lower',ev',rpt1,_,_,physical'⟩ :=
      every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth a' positive'
    have sr := exact_reports_for_one_outcome_and_occurrence_agree rpt rpt0
    have sr' := exact_reports_for_one_outcome_and_occurrence_agree rpt' rpt1
    rw [←sr] at ev
    rw [←sr'] at ev'
    have h := (scoped_canonical_original_file_checker_holds.1 f q c r w0 sc a).mpr
      ⟨p,lower,ev,physical⟩
    have h' := (scoped_canonical_original_file_checker_holds.1 f q' c' r w1 sc a').mpr
      ⟨p',lower',ev',physical'⟩
    exact False.elim (Bool.noConfusion ((one_report_cannot_replay_at_a_distinct_original_occurrence
      sc a a' different h).symm.trans h'))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
