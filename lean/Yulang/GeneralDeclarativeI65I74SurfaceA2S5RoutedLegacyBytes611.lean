import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedEntry611

/-! Exact byte-level boundary for the old evidence meaning, still
separate from physical address checking. AuthoredFile and CallAt
are recovered after accepting; neither is a caller-supplied premise. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 Packet609 Canonical610

theorem routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkLegacy b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [routed_legacy_is_observationally_equal_on_all_byte_inputs]
  constructor
  · intro ran
    cases lower : lowerOriginalPacket b q with
    | none => simp [checkLegacyBytesReference,lower] at ran
    | some p =>
      obtain ⟨auth,_,c,call⟩ :=
        lower_original_packet_recovers_an_authored_file_and_call_without_input_assumptions lower
      have checked : Legacy.checkLegacyView b p.original q r w = true := by
        simpa [checkLegacyBytesReference,lower] using ran
      exact ⟨p.original,c,p,auth,call,rfl,
        (Legacy.legacy_view_accepts_exactly_the_frozen_file_evidence_at_this_lowering auth call lower).mp checked⟩
  · rintro ⟨f,c,p,auth,call,lower,evidence⟩
    have same := evidence.1.1
    rw [checkLegacyBytesReference,lower]
    simp only [same]
    exact (Legacy.legacy_view_accepts_exactly_the_frozen_file_evidence_at_this_lowering auth call lower).mpr evidence

theorem routed_legacy_bytes_also_refuse_cross_occurrence_report_reuse
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') (genuine : checkLegacy b q r w = true) :
    checkLegacy b q' r w' = false := by
  cases other : checkLegacy b q' r w' with
  | false => rfl
  | true =>
    obtain ⟨f,c,_,auth,call,_,_⟩ :=
      routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mp genuine
    obtain ⟨f',c',_,auth',call',_,_⟩ :=
      routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mp other
    have eq := Option.some.inj
      ((authoredAssociatedDecoderComplete auth').symm.trans (authoredAssociatedDecoderComplete auth))
    subst f'
    have sc := auth.2.1
    rw [auth.1,←legacy_original_file_entry_agrees_with_routed_legacy_bytes sc call] at genuine
    have refused := legacy_file_entry_also_keeps_the_report_bound_to_the_original_occurrence sc call call'
      (w' := w') different genuine
    rw [auth.1,←legacy_original_file_entry_agrees_with_routed_legacy_bytes sc call',refused] at other
    contradiction

theorem routed_physical_acceptance_implies_routed_legacy_acceptance_on_all_bytes
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire}
    (ran : checkPhysical b q r w = true) : checkLegacy b q r w = true := by
  obtain ⟨f,c,p,auth,call,lower,evidence,physical⟩ :=
    routed_physical_certification_recovers_authorship_and_physical_evidence.mp ran
  exact routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mpr
    ⟨f,c,p,auth,call,lower,evidence⟩

/-- An actual split decision means the written claim really satisfies
the old proof's full fit condition and fails specifically at the
physical write reservation. It is not a generic resolution failure. -/
theorem routed_split_decision_is_exactly_old_evidence_without_physical_reservation
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    (checkLegacy b q r w = true ∧ checkPhysical b q r w = false) ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w ∧ ¬ OriginalPhysicalWire b f q c w := by
  constructor
  · rintro ⟨old,no⟩
    obtain ⟨f,c,p,auth,call,lower,ev⟩ :=
      routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mp old
    refine ⟨f,c,p,auth,call,lower,ev,?_⟩
    intro phys
    have yes := routed_physical_certification_recovers_authorship_and_physical_evidence.mpr
      ⟨f,c,p,auth,call,lower,ev,phys⟩
    rw [no] at yes
    contradiction
  · rintro ⟨f,c,p,auth,call,lower,ev,notPhysical⟩
    refine ⟨routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mpr
      ⟨f,c,p,auth,call,lower,ev⟩,?_⟩
    cases verdict : checkPhysical b q r w with
    | false => rfl
    | true =>
      obtain ⟨f',c',p',auth',call',low',weak,physical⟩ :=
        routed_physical_certification_recovers_authorship_and_physical_evidence.mp verdict
      have same := Option.some.inj
        ((authoredAssociatedDecoderComplete auth').symm.trans (authoredAssociatedDecoderComplete auth))
      subst f'
      have atLeft : atStmt f q = some (.call c) := call
      have atRight : atStmt f q = some (.call c') := call'
      have cEq := Stmt.call.inj (Option.some.inj (atLeft.symm.trans atRight))
      subst c'
      exact False.elim (notPhysical physical)

private theorem recover_write_rows_from_two_projections (rows : List (Nat × WrittenOutput)) :
    (rows.map Prod.fst).zip (rows.map Prod.snd) = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih => cases row; simp [ih]

private theorem equal_erased_wires_with_equal_destinations_are_equal {a b : I116.FileWire}
    (fields : Legacy.eraseDestinations a = Legacy.eraseDestinations b)
    (destinations : a.core.writePlaces.map Prod.fst = b.core.writePlaces.map Prod.fst) :
    a = b := by
  have outputs := congrArg (fun w : I116.FileWire => w.core.writePlaces.map Prod.snd) fields
  simp only [Legacy.erasure_keeps_the_ordered_written_outputs] at outputs
  have sameRows : a.core.writePlaces = b.core.writePlaces := by
    rw [←recover_write_rows_from_two_projections a.core.writePlaces,
      ←recover_write_rows_from_two_projections b.core.writePlaces,destinations,outputs]
  cases a with
  | mk a ra rx =>
    cases b with
    | mk b sa sx =>
      cases a
      cases b
      simp only [Legacy.eraseDestinations,I116.FileWire.mk.injEq,Wire.mk.injEq] at fields ⊢
      exact ⟨⟨fields.1.1,fields.1.2.1,fields.1.2.2.1,fields.1.2.2.2.1,
        fields.1.2.2.2.2.1,sameRows,fields.1.2.2.2.2.2.2⟩,fields.2⟩

/-- A split verdict comes with a positive physical wire for the same
report. This identifies a noncanonical destination, not a different
source outcome or a report defect. The candidate repair is evidence,
not a change made to the claimed wire or to the compiler. -/
theorem a_split_verdict_has_a_canonical_alternative_for_the_same_report
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire}
    (old : checkLegacy b q r w = true) (no : checkPhysical b q r w = false) :
    ∃ correct, checkPhysical b q r correct = true ∧
      Legacy.eraseDestinations w = Legacy.eraseDestinations correct ∧
      w.core.writePlaces.map Prod.fst ≠ correct.core.writePlaces.map Prod.fst := by
  obtain ⟨f,c,p,auth,call,lower,ev⟩ :=
    routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.mp old
  obtain ⟨_,s,a,pos,rpt,shape,reads⟩ := ev
  obtain ⟨p',r',correct,lower',correctEv,rpt',shape',reads',physical⟩ :=
    every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth call pos
  have rEq := exact_reports_for_one_outcome_and_occurrence_agree rpt rpt'
  subst r'
  have yes := routed_physical_certification_recovers_authorship_and_physical_evidence.mpr
    ⟨f,c,p',auth,call,lower',correctEv,physical⟩
  have erased := Legacy.exact_authored_wires_with_the_same_ordered_writes_agree_after_erasure
    shape shape' (reads.1.trans reads'.1.symm)
  refine ⟨correct,yes,erased,?_⟩
  intro same
  have eq := equal_erased_wires_with_equal_destinations_are_equal erased same
  rw [←eq,no] at yes
  contradiction

theorem a_legacy_accepted_empty_write_list_is_already_physical
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire}
    (old : checkLegacy b q r w = true) (empty : w.core.writePlaces = []) :
    checkPhysical b q r w = true := by
  cases test : checkPhysical b q r w with
  | true => rfl
  | false =>
    obtain ⟨correct,_,same,different⟩ := a_split_verdict_has_a_canonical_alternative_for_the_same_report old test
    have outputs := congrArg (fun w : I116.FileWire => w.core.writePlaces.map Prod.snd) same
    simp only [Legacy.erasure_keeps_the_ordered_written_outputs,empty,List.map_nil] at outputs
    have exactEmpty := List.map_eq_nil_iff.mp outputs.symm
    exact False.elim (different (by rw [empty,exactEmpty]))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
