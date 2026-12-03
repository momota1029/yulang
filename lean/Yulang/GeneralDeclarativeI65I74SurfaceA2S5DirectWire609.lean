import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectComplete609

/-! Actual no-child output yields an exact I116 wire and freshly
encoded output rows, including the honest zero-row case. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S4 S5 PostOutput
open SurfaceA1Goal570 (key)

def wireOfChildlessTicket (f : File) (c : Call) (t : ChildlessTicket) : I116.FileWire :=
  let root := t.root
  let marks := (I116.authoredEntries f).filterMap fun e =>
    if e.declaration.role == root.declaration.role
    then some (e.ordinal,I116.appliesToReceiver root.declaration.role c.method e) else none
  let slots := match t.post.action with | .noOutput => [] | .literal _ writer _ _ => [writer.id]
  ⟨⟨0,root.ordinal,none,marks,[],slots.zip t.after.writes,t.after.steps⟩,
    t.rawAddresses,t.rawSteps⟩

structure ExactDirectPhysicalWire (f : File) (q : Nat) (c : Call)
    (p : Prepared) (t : ChildlessTicket) (w : I116.FileWire) : Prop where
  source : I116.ExactAuthoredWire f q c ⟨t.root,none⟩ t.after w
  outputRows : w.core.writePlaces.map Prod.snd = t.after.writes
  distinct : (w.core.writePlaces.map Prod.fst).Nodup
  fresh : ∀ row ∈ w.core.writePlaces, notOldInputSlot f q row.1
  fitted : ∃ written, w.core.writePlaces.mapM (encodedWrite f) = some written ∧
    ∃ m : GeneralNominalCommonBridge.Assignment,
      GeneralDeclarativeHead320.Models
        {raw p.scheme with equations := (raw p.scheme).equations ++ written} m

private theorem actual_direct_value_encodes_its_own_named_write
    {f : File} {w : WrittenOutput} {slot val : Nat}
    (observed : enumCtor f w.chosenValue = some val) :
    encodedWrite f (slot,w) = some (literalRow slot val) := by
  unfold enumCtor at observed
  cases atName : enumAtName f w.chosenValue with
  | none => simp [atName] at observed
  | some i =>
    simp [atName] at observed
    simp [encodedWrite,literalRow,atName,observed]

theorem checked_childless_ticket_has_exact_i116_wire_and_fitted_writes
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {t : ChildlessTicket}
    (h : ExactChildlessTicket b f q c p t) :
    ExactDirectPhysicalWire f q c p t (wireOfChildlessTicket f c t) := by
  have link := h.effect
  have noWhere := link.2.2.1
  have wire : I116.ExactAuthoredWire f q c ⟨t.root,none⟩ t.after (wireOfChildlessTicket f c t) := by
    exact ⟨rfl,h.rawAddresses,h.rawSteps,rfl,rfl,rfl,by simp [wireOfChildlessTicket,noWhere],rfl⟩
  obtain ⟨d,_,_,effect⟩ := h.result.exactEffect
  have effectLink := link.2.2.2.2.2
  cases what : t.post.action with
  | noOutput =>
    rw [what] at effect
    cases items : t.after.writes with
    | nil =>
      have fit := effect.2.2
      refine ⟨wire,by simp [wireOfChildlessTicket,what,items],by simp [wireOfChildlessTicket,what],?_,?_⟩
      · intro _ contradictionMem
        simp [wireOfChildlessTicket,what] at contradictionMem
      · exact ⟨[],by simp [wireOfChildlessTicket,what],p.leastModel,by simpa using fit⟩
    | cons w other => simp [what,items] at effectLink
  | literal e res address val =>
    rw [what] at effect
    cases items : t.after.writes with
    | nil => simp [what,items] at effectLink
    | cons w other =>
      cases other with
      | cons bad rest => simp [what,items] at effectLink
      | nil =>
        have fields : w.writer = res.source ∧ w.ordinal = res.implOrdinal ∧ w.rhsSite = res.mark.span ∧
            SurfaceA1Goal570.labelKey w.field = e.name ∧ enumCtor f w.chosenValue = some val ∧
            t.after.steps = [pickStamp t.root,.write w] := by
          simpa [what,items] using effectLink
        obtain ⟨o,name,i,_,_,_,_,_,_,_,_,_,_,_,fresh,_,_,fit,_,valEq⟩ := effect
        have positions : (wireOfChildlessTicket f c t).core.writePlaces = [(res.id,w)] := by
          simp [wireOfChildlessTicket,what,items]
        have code := actual_direct_value_encodes_its_own_named_write (slot := res.id) fields.2.2.2.2.1
        refine ⟨wire,by simp [positions,items],by simp [positions],?_,?_⟩
        · intro row mem
          have same : row = (res.id,w) := by simpa [positions] using mem
          subst row
          exact fresh
        · refine ⟨[literalRow res.id (key i)],?_,overwriteLiteral p.leastModel res.id (key i),?_⟩
          · simp [positions,code,valEq]
          · exact fit

theorem checked_childless_original_call_supplies_its_report_and_fitted_wire
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c) (checked : checkChildlessTicket b q t = true) :
    ∃ p report, rosterOriginal b q = some (p,[t.post.root.seat]) ∧
      ExactChildlessTicket b f q c p t ∧ I116.ExactAuthoredReport f q c ⟨t.root,none⟩ t.after report ∧
      ExactDirectPhysicalWire f q c p t (wireOfChildlessTicket f c t) := by
  obtain ⟨p,roster,exact⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth call checked
  obtain ⟨s,mark,_,_⟩ := exact.result.exactRoot.pre.exactRoster.prepared.scheme.prefixExact.2.1
  let report : Report := ⟨c.span s.span,sourceDict ⟨t.root,none⟩,
    t.root.declaration.rhsSpan t.root.span,none,t.after.steps⟩
  exact ⟨p,report,roster,exact,⟨rfl,rfl,⟨s,mark,rfl⟩,rfl,rfl⟩,
    checked_childless_ticket_has_exact_i116_wire_and_fitted_writes exact⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
