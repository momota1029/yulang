import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectWire609

/-! The second I116 arm is covered with the same file-only signature.
This scoped boundary says which physical bytes/effect are checked. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S4 S5

def ScopedOriginalI116Childless609 : Prop :=
  ∀ b f q c root after, AuthoredFile b f → CallAt f q c →
    I116.sourceHeadPick f c = some ⟨root,none⟩ →
    (I116.SourceAccepts f c ⟨root,none⟩ after ↔
      ∃ t p report, checkChildlessTicket b q t = true ∧ t.root = root ∧ t.after = after ∧
        rosterOriginal b q = some (p,[t.post.root.seat]) ∧ ExactChildlessTicket b f q c p t ∧
        I116.ExactAuthoredReport f q c ⟨t.root,none⟩ t.after report ∧
        ExactDirectPhysicalWire f q c p t (wireOfChildlessTicket f c t))

theorem unchanged_i116_original_childless_boundary_holds : ScopedOriginalI116Childless609 := by
  intro b f q c root after auth call pick
  constructor
  · intro chosen
    obtain ⟨t,p,checked,rootEq,afterEq,roster,ctx⟩ :=
      i116_accepted_no_child_has_its_fitted_direct_ticket auth call pick chosen
    obtain ⟨p',report,roster',_,exactReport,wire⟩ :=
      checked_childless_original_call_supplies_its_report_and_fitted_wire auth call checked
    have same := (Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))).1
    subst p'
    exact ⟨t,p,report,checked,rootEq,afterEq,roster,ctx,exactReport,wire⟩
  · rintro ⟨t,_,_,_,rootEq,afterEq,_,exact,_,_⟩
    simpa only [rootEq,afterEq] using exact.independent

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
