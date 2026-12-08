import Yulang.I146FamilyWidthCommonReaderC703

/-! Uniform source statements for the other family routes through the
same reader. Callback fallback is caused by a real lexical read of a
frame-free argument, not a case registered by name. -/
namespace Yulang.I146.C703.FamilyReader

open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697
open Yulang.I145.C697.Emitter
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port Centers Draft)
open Yulang.I146.C702.Records (afterWidth earlyWidth trimWidth)
open Yulang.I146.C702.Records.Policy (visitWith afterWidthReadback)

variable {n key : Nat} {table : Table n}

abbrev Exact (i : SymbolicEntry.Input n) : Prop :=
  ∃ r : Readback (Port n), readback i.table i.ast = some r ∧
    ∀ v out, Typed (Program.family (s := 1) i) v out ↔ ∃ p, Centers v p ∧ r.Up 1 p out

set_option maxHeartbeats 2000000 in
theorem the_ordinary_send_still_visits_the_same_frames (p : Yulang.I146.C701.Send.Sites table) :
    visitWith (s := 1) afterWidth table [] p.input.ast 0 = some (Yulang.I146.C701.Send.visited p,1) := by
  obtain ⟨r,h,d,sends,handles⟩ := p
  simp [Yulang.I146.C701.Send.Sites.input,SymbolicEntry.author,visitWith,Emitter.request,Emitter.handler,Emitter.lookup,sends,handles,
    Emitter.use,Emitter.Step.pure,CompTerm.pure,Emitter.apply,Emitter.makeLambda,Emitter.collect,
    Emitter.join,Emitter.merge,Emitter.meet,Emitter.eqTy,Emitter.eqRow,Emitter.sameBase,
    Emitter.Need.trivial,Emitter.select,Named.minus,Yulang.I146.C701.Send.shape,Yulang.I146.C701.Send.center,Yulang.I146.C701.Send.outputRow,localName,centerName,CompTerm.var,
    CommonEffectRequestGeneration.Permission.allows,bind,Option.pure_def,Yulang.I146.C701.Send.visited,
    Emitter.Need.names,Yulang.I145.C696.Readback.typeSlots,Yulang.I145.C696.Readback.rowSlots,
    CompTerm.subst,TyTerm.subst,RowTerm.subst,afterWidth,earlyWidth,trimWidth]

theorem ordinary_send_width_does_not_change_the_public_draft (p : Yulang.I146.C701.Send.Sites table) :
    widthDraft (s := 1) table p.input.ast = some (Yulang.I146.C701.Send.publicSend p) := by
  rw [widthDraft,the_ordinary_send_still_visits_the_same_frames]
  rfl

theorem shared_family_reader_covers_arbitrary_alignment_sites (p : Yulang.I146.C701.Send.Sites table) : Exact p.input := by
  obtain ⟨r,old,all⟩ := Yulang.I146.C701.Send.all_source_sends_are_checked p
  obtain ⟨ledger,ran,selected⟩ := Yulang.I146.C701.Send.actual_visited_send_closes p
  change (Yulang.I146.C698.Shared.Assembly.selectedDraft table p.input.ast).bind
    (fun d => Yulang.I146.C698.Shared.checked d.allowed d.code) = some r at old
  have same : Yulang.I146.C698.Shared.Assembly.selectedDraft table p.input.ast = some (Yulang.I146.C701.Send.publicSend p) := by
    simp [Yulang.I146.C698.Shared.Assembly.selectedDraft,Yulang.I146.C698.Shared.Assembly.ordinaryDraft,ran,selected]
  rw [same] at old
  exact ⟨r,(actual_width_draft_is_not_replaced_by_a_fallback _ _ _
    (ordinary_send_width_does_not_change_the_public_draft p)).trans old,all⟩

theorem callbacks_remain_unavailable_to_any_ordinary_close_hook
    (p : Yulang.I146.C701.Callback.Trace table key) (cl : Yulang.I146.C702.Records.Policy.Close n)
    (site : Nat) (env : List (Saved n)) :
    visitWith cl table (.mono (.var (localName site))::env) p.ast (site+1) = none := by
  induction p with
  | leaf op ref found identity perm allowed b => rfl
  | pair l r il ir =>
    simp only [Yulang.I146.C701.Callback.Trace.ast,visitWith,bind,il,Option.bind_none]

theorem callback_uses_the_same_existing_shared_tail_draft (p : Yulang.I146.C701.Callback.Trace table key) :
    readback (s := 1) table p.input.ast = Yulang.I146.C698.Shared.Assembly.presentation table p.input.ast := by
  apply width_failure_keeps_the_whole_old_presentation
  change (do
    let (packet,cut) ← visitWith afterWidth table [] (.lam p.ast) 0
    if packet.needs.isEmpty ∧
      (Yulang.I145.C696.Readback.codeSlots (packet.code.rename (FiniteAdapter.classify cut))).all
        FiniteAdapter.visibleName then
      some (Draft.mk [] (packet.code.rename (Yulang.I146.C698.Shared.Assembly.liftName ∘ FiniteAdapter.classify cut)))
    else none) = _
  simp only [visitWith,bind,callbacks_remain_unavailable_to_any_ordinary_close_hook,Option.bind_none]

theorem shared_family_reader_preserves_every_same_mask_callback_case
    (p : Yulang.I146.C701.Callback.Trace table key) : Exact p.input := by
  obtain ⟨r,ran,all⟩ := Yulang.I146.C701.Callback.any_callback_trace_is_an_actual_checked_scheme p
  exact ⟨r,(callback_uses_the_same_existing_shared_tail_draft p).trans ran,all⟩

theorem shared_family_reader_has_the_actual_required_annotated_callback :
    Exact Yulang.I145.C697.Tail.Actual.input :=
  shared_family_reader_preserves_every_same_mask_callback_case (Yulang.I146.C701.Callback.leaf .unit)

end Yulang.I146.C703.FamilyReader
