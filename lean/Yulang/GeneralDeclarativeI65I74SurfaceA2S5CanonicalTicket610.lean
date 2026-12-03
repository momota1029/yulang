import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalRead610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609 PostOutput

theorem original_call_has_its_written_anchor {f : File} {q : Nat} {c : Call}
    (call : CallAt f q c) :
    ∃ a : SurfaceA1Goal570.Located Stmt, f.rows[q]? = some a ∧ a.value = .call c :=
  Option.map_eq_some_iff.mp call

theorem direct_read_forces_no_release_read {b : ByteArray} {f : File} {q : Nat}
    {c : Call} {t : ChildlessTicket} (auth : AuthoredFile b f) (call : CallAt f q c)
    (h : readChildlessTicket b q = some t) : readReleaseTicket b q = none := by
  cases eq : readReleaseTicket b q with
  | none => rfl
  | some v => exact False.elim (the_original_ground_and_childless_checks_cannot_both_accept_one_call
      auth call (checking_childless_ticket_recomputes_original_effect.mpr h)
      (release_ticket_recomputes_from_the_original_file.mpr eq))

theorem release_read_forces_no_direct_read {b : ByteArray} {f : File} {q : Nat}
    {c : Call} {t : ReleaseTicket} (auth : AuthoredFile b f) (call : CallAt f q c)
    (h : readReleaseTicket b q = some t) : readChildlessTicket b q = none := by
  cases eq : readChildlessTicket b q with
  | none => rfl
  | some v => exact False.elim (the_original_ground_and_childless_checks_cannot_both_accept_one_call
      auth call (checking_childless_ticket_recomputes_original_effect.mpr eq)
      (release_ticket_recomputes_from_the_original_file.mpr h))

theorem two_source_accepted_outcomes_at_the_same_call_agree
    {f : File} {c : Call} {s s' : Pick} {a a' : After}
    (h : I116.SourceAccepts f c s a) (h' : I116.SourceAccepts f c s' a') :
    s = s' ∧ a = a' := by
  change I116.sourceOutcome f c = .accepted s a at h
  change I116.sourceOutcome f c = .accepted s' a' at h'
  exact Outcome.accepted.inj (h.symm.trans h')

theorem physical_file_evidence_recomputes_the_exact_report_and_wire
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Packet} {r : Report} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (h : ExactPhysicalFileEvidence b f q c p r w) : pairFromTickets b f q = some (r,w) := by
  obtain ⟨anchor,atAnchor,anchorCall⟩ := original_call_has_its_written_anchor call
  obtain ⟨⟨_,s,a,pos,rpt,_,_⟩,physical⟩ := h
  rcases physical with ⟨t,ok,rfl⟩ | ⟨t,ok,rfl⟩
  · obtain ⟨_,_,exact⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth call ok
    obtain ⟨rfl,rfl⟩ := two_source_accepted_outcomes_at_the_same_call_agree pos exact.independent
    have same := exact_reports_for_one_outcome_and_occurrence_agree rpt (reportAt_is_exact atAnchor)
    have hread := checking_childless_ticket_recomputes_original_effect.mp ok
    have other := direct_read_forces_no_release_read auth call hread
    simp [pairFromTickets,atAnchor,anchorCall,hread,other,same]
  · obtain ⟨_,_,_,_,exact⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes auth call ok
    obtain ⟨rfl,rfl⟩ := two_source_accepted_outcomes_at_the_same_call_agree pos exact.independent
    have same := exact_reports_for_one_outcome_and_occurrence_agree rpt (reportAt_is_exact atAnchor)
    have hread := release_ticket_recomputes_from_the_original_file.mp ok
    have other := release_read_forces_no_direct_read auth call hread
    simp [pairFromTickets,atAnchor,anchorCall,hread,other,same]

theorem a_returned_pair_requires_a_source_positive_original_ticket
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (run : pairFromTickets b f q = some (r,w)) : ∃ s a, I116.SourceAccepts f c s a := by
  obtain ⟨anchor,atAnchor,anchorCall⟩ := original_call_has_its_written_anchor call
  cases direct : readChildlessTicket b q with
  | none =>
    cases release : readReleaseTicket b q with
    | none => simp [pairFromTickets,atAnchor,anchorCall,direct,release] at run
    | some t =>
      obtain ⟨_,_,_,_,exact⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes auth call
        (release_ticket_recomputes_from_the_original_file.mpr release)
      exact ⟨t.pick,t.after,exact.independent⟩
  | some t =>
    obtain ⟨_,_,exact⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth call
      (checking_childless_ticket_recomputes_original_effect.mpr direct)
    exact ⟨⟨t.root,none⟩,t.after,exact.independent⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
