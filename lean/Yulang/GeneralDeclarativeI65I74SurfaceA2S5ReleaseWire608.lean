import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseTicket608

/-! Pack the verified two slots into the I116-shaped wire and real
post-write equations. No autonomous Packet lowerer is claimed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key)

def wireFromTicket (f : File) (c : Call) (t : ReleaseTicket) : I116.FileWire :=
  let r := t.pick.root
  ⟨⟨0,r.ordinal,t.pick.child.map Entry.ordinal,
    (I116.authoredEntries f).filterMap (fun e =>
      if e.declaration.role == r.declaration.role then
        some (e.ordinal,I116.appliesToReceiver r.declaration.role c.method e) else none),
    (match r.declaration.whereClause,c.operand with
      | some cl,.variant n _ => (I116.authoredEntries f).filterMap fun e =>
          if e.declaration.role == cl.role then some (e.ordinal,e.declaration.head == .named n) else none
      | _,_ => []),
    [t.post.plan.child.outputSlot,t.post.parentSlot].zip t.after.writes,t.after.steps⟩,
    t.rawAddresses,t.rawSteps⟩

private theorem release_link_reads_exactly_two_named_write_values
    {f : File} {posted : PostedParent} {s : Pick} {a : After}
    (link : releaseLink f posted s a) :
    ∃ x y, a.writes = [x,y] ∧ enumCtor f x.chosenValue = some posted.childAfter ∧
      enumCtor f y.chosenValue = some posted.parentAfter := by
  unfold releaseLink at link
  split at link
  next leaf x y cl grant a' b' c' d' =>
    exact ⟨x,y,b',link.2.2.2.2.2.2.2.2.2.2.2.2.1,link.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  next => contradiction

private theorem an_observed_constructor_encodes_the_actual_named_write
    {f : File} {write : WrittenOutput} {slot ctor : Nat}
    (read : enumCtor f write.chosenValue = some ctor) :
    encodedWrite f (slot,write) = some (literalRow slot ctor) := by
  unfold enumCtor at read
  cases h : enumAtName f write.chosenValue with
  | none => simp [h] at read
  | some source =>
    simp [h] at read
    simp [encodedWrite,h,literalRow,read]

structure TicketPhysicalWire (f : File) (q : Nat) (c : Call)
    (p : Prepared) (t : ReleaseTicket) (w : I116.FileWire) : Prop where
  shape : I116.ExactAuthoredWire f q c t.pick t.after w
  ordered : w.core.writePlaces.map Prod.snd = t.after.writes
  disjoint : (w.core.writePlaces.map Prod.fst).Nodup
  newIds : ∀ row ∈ w.core.writePlaces, notOldInputSlot f q row.1
  encoded : w.core.writePlaces.mapM (encodedWrite f) = some
    [literalRow t.post.plan.child.outputSlot t.post.plan.child.input.ctor,
     literalRow t.post.parentSlot t.post.plan.ctor]
  fit : GeneralDeclarativeHead320.Models
    { raw p.scheme with equations := (raw p.scheme).equations ++
      [literalRow t.post.plan.child.outputSlot t.post.plan.child.input.ctor,
       literalRow t.post.parentSlot t.post.plan.ctor] }
    (postBoth p.leastModel t.post.plan.child.outputSlot t.post.plan.child.input.ctor
      t.post.parentSlot t.post.plan.ctor)

theorem a_checked_release_supplies_the_exact_wire_and_original_encoded_rows
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {t : ReleaseTicket}
    (ticket : ExactReleaseTicket b f q c p t) :
    TicketPhysicalWire f q c p t (wireFromTicket f c t) := by
  obtain ⟨x,y,rows,oldValue,newValue⟩ := release_link_reads_exactly_two_named_write_values ticket.actual
  have shape : I116.ExactAuthoredWire f q c t.pick t.after (wireFromTicket f c t) :=
    ⟨rfl,ticket.addr,ticket.emptyRawSteps,rfl,rfl,rfl,rfl,rfl⟩
  have current : t.post.parentSlot = t.post.plan.source.id := ticket.post.physicalSlot
  have distinct : t.post.plan.child.outputSlot ≠ t.post.parentSlot := by
    rw [current]
    exact Ne.symm ticket.post.original.notChild
  have old : notOldInputSlot f q t.post.plan.child.outputSlot := by
    rw [ticket.post.original.settled.written.reserved]
    exact ticket.post.original.settled.written.source.writerFresh
  have fresh : notOldInputSlot f q t.post.parentSlot := by
    rw [current]
    exact ticket.post.original.fresh
  have positions : (wireFromTicket f c t).core.writePlaces =
      [(t.post.plan.child.outputSlot,x),(t.post.parentSlot,y)] := by
    simp [wireFromTicket,rows]
  have xValue := an_observed_constructor_encodes_the_actual_named_write
    (slot := t.post.plan.child.outputSlot) oldValue
  have yValue := an_observed_constructor_encodes_the_actual_named_write
    (slot := t.post.parentSlot) newValue
  have previous : t.post.childAfter = t.post.plan.child.input.ctor :=
    ticket.post.sameChild.trans ticket.post.original.settled.written.literal
  refine ⟨shape,by simp [positions,rows],by simp [positions,distinct],?_,?_,?_⟩
  · intro row mem
    simp [positions] at mem
    rcases mem with a | a
    · subst row
      exact old
    · subst row
      exact fresh
  · simp [positions,xValue,yValue,previous,ticket.post.actualParent]
  · simpa [appendParentLiteral,appendLiteral,List.append_assoc] using ticket.post.fit

theorem a_checked_release_has_a_report_from_the_original_call_anchor
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ReleaseTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkReleaseTicket b q t = true) :
    ∃ p ss report, rosterOriginal b q = some (p,ss) ∧
      I116.ExactAuthoredReport f q c t.pick t.after report ∧
      TicketPhysicalWire f q c p t (wireFromTicket f c t) := by
  obtain ⟨p,ss,found,roster,ticket⟩ :=
    a_checked_release_has_exact_original_trace_and_fitted_post_writes auth call checked
  obtain ⟨anchor,atSite,_,_⟩ := roster.prepared.scheme.prefixExact.2.1
  let report : Report := ⟨c.span anchor.span,sourceDict t.pick,
    t.pick.root.declaration.rhsSpan t.pick.root.span,
    t.pick.child.map (fun x => x.declaration.rhsSpan x.span),t.after.steps⟩
  exact ⟨p,ss,report,found,⟨rfl,rfl,⟨anchor,atSite,rfl⟩,rfl,rfl⟩,
    a_checked_release_supplies_the_exact_wire_and_original_encoded_rows ticket⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
