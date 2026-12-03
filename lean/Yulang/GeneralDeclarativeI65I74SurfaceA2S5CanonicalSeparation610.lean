import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalRefusal610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609 PostOutput
open InputCoordinates475 (rawAt)

/-- At a genuinely written childless literal, the old evidence accepts
two different wires with one original Packet and one exact report.
The physical file-first checker accepts the source wire only. -/
theorem a_genuine_direct_write_separates_old_evidence_from_the_canonical_entry
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket}
    {e : GeneralDeclarations.Equation} {res : S2.Reservation} {address value : Nat}
    (auth : AuthoredFile b f) (call : CallAt f q c) (checked : checkChildlessTicket b q t = true)
    (action : t.post.action = .literal e res address value) :
    ∃ p r w w', lowerOriginalPacket b q = some p ∧ w ≠ w' ∧
      I116.ExactFileEvidence f q c p r w ∧ I116.ExactFileEvidence f q c p r w' ∧
      checkOriginalBytes b q r w = true ∧ checkOriginalBytes b q r w' = false := by
  obtain ⟨prep,r,roster,exact,rpt,wire⟩ :=
    checked_childless_original_call_supplies_its_report_and_fitted_wire auth call checked
  obtain ⟨p,_,_,lower,_,_,_,_,_⟩ :=
    every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth call exact.independent
  obtain ⟨prep',seat,roster',_,_,src,rawEq,_⟩ :=
    successful_original_packet_has_the_exact_live_prewrite_context auth call lower
  have eq := (Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))).1
  subst prep'
  obtain ⟨rows,enc,m,fit⟩ := wire.fitted
  have fitted : ReadsPostWrites f q p t.after (wireOfChildlessTicket f c t).core :=
    ⟨wire.outputRows,wire.distinct,wire.fresh,rows,enc,m,by rwa [rawEq]⟩
  have ea : I116.ExactFileEvidence f q c p r (wireOfChildlessTicket f c t) :=
    ⟨src,⟨t.root,none⟩,t.after,exact.independent,rpt,wire.source,fitted⟩
  obtain ⟨other,_,_,_,_,eb,different⟩ :=
    fixed_i116_evidence_does_not_force_a_direct_write_to_its_source_slot call exact action src rawEq rpt
  have unequal : wireOfChildlessTicket f c t ≠ other :=
    fun eq => different (congrArg (fun w : I116.FileWire => w.core.writePlaces) eq.symm)
  exact ⟨p,r,wireOfChildlessTicket f c t,other,lower,unequal,ea,eb,
    (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mpr ⟨p,lower,ea,Or.inl ⟨t,checked,rfl⟩⟩,
    any_different_write_reservations_are_rejected_even_with_the_same_authored_steps auth call checked different⟩

/-- No checker that allows at most one wire per fixed original report
can implement the old equivalence at this literal with this lowering.
This says nothing against the old existential goal's allowing a wider
(non-canonical) checker or a separately chosen lowerer. -/
theorem a_one_wire_checker_cannot_implement_the_old_pointwise_iff_at_a_direct_literal
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket}
    {e : GeneralDeclarations.Equation} {res : S2.Reservation} {address value : Nat}
    (auth : AuthoredFile b f) (call : CallAt f q c) (checked : checkChildlessTicket b q t = true)
    (action : t.post.action = .literal e res address value) (verify : Report → I116.FileWire → Bool)
    (atMostOne : ∀ r w w', verify r w = true → verify r w' = true → w = w')
    (oldIH : ∀ r w, verify r w = true ↔
      ∃ p, lowerOriginalPacket b q = some p ∧ I116.ExactFileEvidence f q c p r w) :
    False := by
  obtain ⟨p,r,w,w',lower,neq,ew,ew',_,_⟩ :=
    a_genuine_direct_write_separates_old_evidence_from_the_canonical_entry auth call checked action
  exact neq (atMostOne r w w' ((oldIH r w).mpr ⟨p,lower,ew⟩) ((oldIH r w').mpr ⟨p,lower,ew'⟩))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
