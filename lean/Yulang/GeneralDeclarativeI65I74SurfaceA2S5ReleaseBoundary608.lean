import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseComplete608

/-! End-to-end for the ground one-child two-write arm, not the
unchanged full I116 runner theorem (which requires a real Packet). -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5

def ScopedOriginalI116GroundRelease608 : Prop :=
  ∀ b f q c root leaf after, AuthoredFile b f → CallAt f q c →
    I116.sourceHeadPick f c = some ⟨root,some leaf⟩ →
    (I116.SourceAccepts f c ⟨root,some leaf⟩ after ↔
      ∃ t p ss report, checkReleaseTicket b q t = true ∧
        t.pick = ⟨root,some leaf⟩ ∧ t.after = after ∧
        rosterOriginal b q = some (p,ss) ∧
        ExactReleaseTicket b f q c p t ∧ I116.ExactAuthoredReport f q c t.pick t.after report ∧
        TicketPhysicalWire f q c p t (wireFromTicket f c t))

theorem unchanged_i116_original_ground_release_boundary_holds :
    ScopedOriginalI116GroundRelease608 := by
  intro b f q c root leaf after auth call pick
  constructor
  · intro positive
    obtain ⟨t,checked,rootEq,afterEq,p,ss,roster,fit⟩ :=
      all_i116_accepted_two_write_calls_reach_the_exact_release_ticket auth call pick positive
    obtain ⟨p',ss',report,roster',authored,wire⟩ :=
      a_checked_release_has_a_report_from_the_original_call_anchor auth call checked
    obtain ⟨sameP,sameSeats⟩ := Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))
    subst p'
    subst ss'
    exact ⟨t,p,ss,report,checked,rootEq,afterEq,roster,fit,authored,wire⟩
  · rintro ⟨t,_,_,_,_,pickEq,afterEq,_,fit,_,_⟩
    simpa only [pickEq,afterEq] using fit.independent


theorem an_independent_source_without_a_positive_trace_has_no_release_ticket
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (negative : ∀ s a, ¬ I116.SourceAccepts f c s a) :
    readReleaseTicket b q = none := by
  cases ran : readReleaseTicket b q with
  | none => rfl
  | some t =>
    obtain ⟨_,_,_,_,exactTicket⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes
      auth call (release_ticket_recomputes_from_the_original_file.mpr ran)
    exact False.elim (negative _ _ exactTicket.independent)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
