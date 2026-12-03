import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PreparedPacket609

/-! The old existential fit permits a fresh, non-source output slot.
This is a specification-boundary separation, not a claim that a
deployed checker accepts it or that the fixed existential goal is false. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open Childless PostOutput
open SurfaceA1Goal570 (key)
open InputCoordinates475 (rawAt)

def replaceDirectWireSlot (w : I116.FileWire) (slot : Nat) (out : WrittenOutput) : I116.FileWire :=
  { w with core := { w.core with writePlaces := [(slot,out)] } }

private theorem encode_same_original_name_at_other_slot
    {f : File} {w : WrittenOutput} {slot val : Nat}
    (read : enumCtor f w.chosenValue = some val) :
    encodedWrite f (slot,w) = some (literalRow slot val) := by
  unfold enumCtor at read
  cases eq : enumAtName f w.chosenValue with
  | none => simp [eq] at read
  | some i =>
    simp [eq] at read
    simp [encodedWrite,literalRow,eq,read]

theorem fixed_i116_evidence_does_not_force_a_direct_write_to_its_source_slot
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {packet : Packet}
    {t : ChildlessTicket} {report : Report}
    {eq : GeneralDeclarations.Equation} {r : S2.Reservation} {address value : Nat}
    (call : CallAt f q c) (exact : ExactChildlessTicket b f q c p t)
    (one : t.post.action = .literal eq r address value)
    (source : I116.SourcePacket f q c packet) (sameRaw : rawAt packet.problem = raw p.scheme)
    (rpt : I116.ExactAuthoredReport f q c ⟨t.root,none⟩ t.after report) :
    ∃ (w : I116.FileWire) (output : WrittenOutput),
      t.after.writes = [output] ∧
      w.core.writePlaces = [(S2.slotId f.rows.length f.rows.length .implResult,output)] ∧
      S2.slotId f.rows.length f.rows.length .implResult ≠ r.id ∧
      I116.ExactFileEvidence f q c packet report w ∧
      w.core.writePlaces ≠ (wireOfChildlessTicket f c t).core.writePlaces := by
  have oldWire := checked_childless_ticket_has_exact_i116_wire_and_fitted_writes exact
  have link := exact.effect.2.2.2.2.2
  obtain ⟨d,loc,_,genuine⟩ := exact.result.exactEffect
  rw [one,ExactDirectAction] at genuine
  obtain ⟨o,name,i,_,_,_,_,_,_,_,reserve,owner,_,_,_,_,_,_,_,_⟩ := genuine
  cases writes : t.after.writes with
  | nil => simp [one,writes] at link
  | cons w rest =>
    cases rest with
    | cons alt tail => simp [one,writes] at link
    | nil =>
      have fields : w.writer = r.source ∧ w.ordinal = r.implOrdinal ∧ w.rhsSite = r.mark.span ∧
          SurfaceA1Goal570.labelKey w.field = eq.name ∧ enumCtor f w.chosenValue = some value ∧
          t.after.steps = [pickStamp t.root,.write w] := by
        simpa [one,writes] using link
      let slot := S2.slotId f.rows.length f.rows.length .implResult
      let changed := replaceDirectWireSlot (wireOfChildlessTicket f c t) slot w
      have context := exact.result.exactRoot.pre.exactRoster.prepared
      have pre := context.scheme.prefixExact
      have fresh := S2.original_slot_is_new_for_call_and_all_written_recursive_binders
        call f.rows.length .implResult
      have mem := List.mem_of_find?_eq_some reserve
      rw [pre.2.2.2.2.2.2.2.2.1] at mem
      obtain ⟨_,_,kind,_,id,_⟩ := S2.reference_reservation_has_real_origin_and_exact_number mem
      have k : r.kind = .implResult := by
        have keys := List.find?_some reserve
        exact (of_decide_eq_true keys).2
      have different : slot ≠ r.id := by
        rw [id,k]
        intro same
        have wrong := (S2.slotId_injective_in_actual_site same).1
        have bound := (List.getElem?_eq_some_iff.mp loc).1
        rw [owner] at wrong
        exact (Nat.ne_of_lt bound) wrong.symm
      have shape : I116.ExactAuthoredWire f q c ⟨t.root,none⟩ t.after changed := oldWire.source
      have rawEncoding := encode_same_original_name_at_other_slot (slot := slot) fields.2.2.2.2.1
      have fit := literal_overwrite_models_the_actual_appended_graph pre context.fitted fresh (ctor := value)
      have weak : ReadsPostWrites f q packet t.after changed.core := by
        refine ⟨writes.symm,by simp [changed,replaceDirectWireSlot],?_,
          [literalRow slot value],?_,overwriteLiteral p.leastModel slot value,?_⟩
        · intro row mem
          have which : row = (slot,w) := by simpa [changed,replaceDirectWireSlot] using mem
          subst row
          exact fresh
        · simp [changed,replaceDirectWireSlot,rawEncoding]
        · rw [sameRaw]
          exact fit
      refine ⟨changed,w,rfl,rfl,different,⟨source,⟨t.root,none⟩,t.after,exact.independent,rpt,shape,weak⟩,?_⟩
      simp [changed,replaceDirectWireSlot,wireOfChildlessTicket,writes,one,different]


/-- Positive source writes must be witnessed by a file-entry read that
uses actual authored reservations, not just fresh fitting places. -/
def OriginalPhysicalWire (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (w : I116.FileWire) : Prop :=
  (∃ t, checkChildlessTicket b q t = true ∧ w = wireOfChildlessTicket f c t) ∨
  (∃ t, checkReleaseTicket b q t = true ∧ w = wireFromTicket f c t)

private theorem a_two_write_source_link_requires_a_genuine_child
    {f : File} {result : PostedParent} {s : Pick} {after : After}
    (linked : releaseLink f result s after) : s.child.isSome = true := by
  unfold releaseLink at linked
  split at linked
  next leaf x y cl grant eq1 eq2 eq3 eq4 => simp [eq1]
  next => contradiction

theorem the_original_ground_and_childless_checks_cannot_both_accept_one_call
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {zero : ChildlessTicket} {two : ReleaseTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkChildlessTicket b q zero = true) (other : checkReleaseTicket b q two = true) :
    False := by
  obtain ⟨_,_,a⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth call checked
  obtain ⟨_,_,_,_,b⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes auth call other
  have a' : I116.sourceOutcome f c = .accepted ⟨zero.root,none⟩ zero.after := a.independent
  have b' : I116.sourceOutcome f c = .accepted two.pick two.after := b.independent
  have same := (Outcome.accepted.inj (a'.symm.trans b')).1
  have physical := a_two_write_source_link_requires_a_genuine_child b.actual
  rw [←same] at physical
  contradiction

theorem a_different_childless_wire_cannot_be_original_physical_evidence
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkChildlessTicket b q t = true)
    (different : w.core.writePlaces ≠ (wireOfChildlessTicket f c t).core.writePlaces) :
    ¬ OriginalPhysicalWire b f q c w := by
  rintro (⟨other,ok,same⟩ | ⟨two,ok,_⟩)
  · have a := checking_childless_ticket_recomputes_original_effect.mp checked
    have b := checking_childless_ticket_recomputes_original_effect.mp ok
    have sameTicket := Option.some.inj (a.symm.trans b)
    subst other
    exact different (congrArg (fun w : I116.FileWire => w.core.writePlaces) same)
  · exact the_original_ground_and_childless_checks_cannot_both_accept_one_call auth call checked ok
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
