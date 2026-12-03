import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyWireView610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Packet609

/-- A test witness for the frozen, weaker proposition only. This
accepts a finite fit at alternative fresh destinations; it must not
be used as a physical output-attestation interface. -/
def checkLegacyView (b : ByteArray) (f : File) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match pairFromTickets b f q with
  | none => false
  | some (r',w') =>
      decide (r = r' ∧ eraseDestinations w = eraseDestinations w') && legacySideChecks f q w

theorem legacy_view_accepts_exactly_the_frozen_file_evidence_at_this_lowering
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Packet} {r : Report} {w : I116.FileWire}
    (auth : AuthoredFile b f) (call : CallAt f q c) (lower : lowerOriginalPacket b q = some p) :
    checkLegacyView b f q r w = true ↔ I116.ExactFileEvidence f q c p r w := by
  constructor
  · intro ok
    cases pair : pairFromTickets b f q with
    | none => simp [checkLegacyView,pair] at ok
    | some output =>
      obtain ⟨r',w'⟩ := output
      have exact := a_recomputed_pair_has_exact_fitted_physical_evidence auth call lower pair
      obtain ⟨⟨src,s,a,pos,rpt,shape,reads⟩,_⟩ := exact
      simp only [checkLegacyView,pair,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,view⟩,checks⟩ := ok
      have shape' := erasure_does_not_change_the_exact_authored_wire_condition.mpr shape
      rw [←view] at shape'
      have outputs := congrArg (fun z : I116.FileWire => z.core.writePlaces.map Prod.snd) view
      simp only [erasure_keeps_the_ordered_written_outputs] at outputs
      exact ⟨src,⟨s,a,pos,rpt,erasure_does_not_change_the_exact_authored_wire_condition.mp shape',
        finite_legacy_checks_construct_a_fitted_model_for_the_claimed_write_places auth call lower
          (outputs.trans reads.1) checks⟩⟩
  · rintro ⟨_,s,a,pos,rpt,shape,reads⟩
    obtain ⟨p',r',w',lp,ev,rpt',shape',reads',physical⟩ :=
      every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence auth call pos
    have pair := physical_file_evidence_recomputes_the_exact_report_and_wire auth call ⟨ev,physical⟩
    have report := exact_reports_for_one_outcome_and_occurrence_agree rpt rpt'
    have view := exact_authored_wires_with_the_same_ordered_writes_agree_after_erasure shape shape'
      (reads.1.trans reads'.1.symm)
    have checks := reads_post_writes_implies_finite_legacy_checks reads
    simp [checkLegacyView,pair,report,view,checks]

def frozenWitnessRunner : I116.FileRunner :=
  ⟨runner.lower,
    fun p r w => checkLegacyView p.original.text.toByteArray p.original p.occurrence r w⟩

theorem frozen_witness_file_entry_recomputes_the_actual_prepared_original
    {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (sc : SyntaxScope f) (call : CallAt f q c) :
    I116.checkOriginalFile frozenWitnessRunner f q r w = true ↔
    ∃ p, frozenWitnessRunner.lower f q = some p ∧ I116.ExactFileEvidence f q c p r w := by
  have auth := authored_scope_has_exact_range sc
  change (match lowerOriginalPacket f.text.toByteArray q with
    | none => false | some p => checkLegacyView p.original.text.toByteArray p.original p.occurrence r w) = true ↔
      ∃ p, lowerOriginalPacket f.text.toByteArray q = some p ∧ I116.ExactFileEvidence f q c p r w
  cases lower : lowerOriginalPacket f.text.toByteArray q with
  | none => simp
  | some p =>
    obtain ⟨_,_,_,_,_,src,_,_⟩ := successful_original_packet_has_the_exact_live_prewrite_context auth call lower
    simp only [src.1,src.2.1]
    rw [legacy_view_accepts_exactly_the_frozen_file_evidence_at_this_lowering auth call lower]
    constructor
    · intro evidence
      exact ⟨p,rfl,evidence⟩
    · rintro ⟨other,same,evidence⟩
      have eq := Option.some.inj same
      subst other
      exact evidence

/-- This is the unmodified I116 existential goal, with a separate
runner witnessing exactly the legacy freshness/fit specification.
It does not select that behavior as the language's physical checker. -/
theorem unchanged_surface_no_false_rejection_A594I116_holds :
    I116.SurfaceNoFalseRejectionA594I116 := by
  refine ⟨frozenWitnessRunner,?_,?_⟩
  · intro f q c r w sc call
    exact frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call
  · intro f q c s a sc call pos
    obtain ⟨p,r,w,lower,ev,rpt,wire,reads,_⟩ :=
      every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence
        (authored_scope_has_exact_range sc) call pos
    exact ⟨p,r,w,lower,ev,rpt,wire,reads,
      (frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call).mpr ⟨p,lower,ev⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
