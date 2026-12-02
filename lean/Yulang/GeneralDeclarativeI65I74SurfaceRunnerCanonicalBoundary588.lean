import Yulang.GeneralDeclarativeI65I74SurfaceRunnerActual588

/-! The old proof obligations constrain readback, not every finite wire
field. This separates C570 A from an unrequested converse for any
independently readable wire. No new language rejection rule is implied. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588
open SurfaceA1Goal570.Positive

theorem adding_a_step_preserves_reference_reads_but_fails_the_file_gate
    {f : File} {q : Nat} {c : Call} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    let changed : SurfaceWire := {w with steps := (0,0)::w.steps}
    ∃ out sel,
      surfaceRunner588.lower f q = some out ∧ SamePacket f q c out ∧
      ExactSelectedReport f c sel r.dictionary r ∧
      ReadsProblem out.problem q r changed ∧ ReadsMarks f c sel changed ∧
      checkOriginalFile588 f q (.source r) (.source changed) = false := by
  dsimp
  obtain ⟨out,sel,lp,source,exactReport,problem,marks⟩ :=
    checked_original_file_uses_its_exact_lowered_problem sc ca ok
  let changed : SurfaceWire := {w with steps := (0,0)::w.steps}
  have different : changed ≠ w := by
    intro eq
    have count := congrArg (fun v : SurfaceWire => v.steps.length) eq
    change ((0,0)::w.steps).length = w.steps.length at count
    simp at count
  have got : check surfaceRunner588 out (.source r) (.source w) = true := by
    unfold checkOriginalFile588 at ok
    simpa [lp] using ok
  exact ⟨out,sel,lp,source,exactReport,problem,marks,
    different_original_report_or_wire_is_not_accepted_by_common_runner ca lp
      ⟨source.1,source.2.1⟩ got (.inr different)⟩

theorem actual_seed_separates_reference_reads_from_canonical_checking :
    ∃ out sel report wire altered,
      surfaceRunner588.lower seedFile 10 = some out ∧
      report.dictionary = seedDictionary ∧
      altered = {wire with steps := (0,0)::wire.steps} ∧
      ExactSelectedReport seedFile seedCall sel seedDictionary report ∧
      ReadsProblem out.problem 10 report altered ∧ ReadsMarks seedFile seedCall sel altered ∧
      checkOriginalFile588 seedFile 10 (.source report) (.source wire) = true ∧
      checkOriginalFile588 seedFile 10 (.source report) (.source altered) = false := by
  obtain ⟨_,r,w,_,ids,ok⟩ := actual_seed_complete_in_combined_surface_runner
  obtain ⟨p,s,low,_,rep,prob,marks,no⟩ :=
    adding_a_step_preserves_reference_reads_but_fails_the_file_gate seed_scope seed_call ok
  exact ⟨p,s,r,w,_,low,ids,rfl,ids ▸ rep,prob,marks,ok,no⟩

/-- One authored file and occurrence cannot accept two different
finite reports or two different finite wires. This is not a uniqueness
claim about every possible representation of the same source text. -/
theorem accepted_authored_file_report_and_wire_are_unique
    {f : File} {q : Nat} {c : Call} {r r' : SelectedReport} {w w' : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true)
    (ok' : checkOriginalFile588 f q (.source r') (.source w') = true) :
    r = r' ∧ w = w' := by
  obtain ⟨p,_,lowered,orig,_,_,_⟩ := checked_original_file_uses_its_exact_lowered_problem sc ca ok
  have passed : check surfaceRunner588 p (.source r) (.source w) = true := by
    unfold checkOriginalFile588 at ok
    rw [lowered] at ok
    exact ok
  constructor
  · apply Classical.byContradiction
    intro ne
    have no := different_original_report_or_wire_is_not_accepted_by_common_runner ca lowered
      ⟨orig.1,orig.2.1⟩ passed (w' := w') (.inl (Ne.symm ne))
    rw [ok'] at no
    contradiction
  · apply Classical.byContradiction
    intro ne
    have no := different_original_report_or_wire_is_not_accepted_by_common_runner ca lowered
      ⟨orig.1,orig.2.1⟩ passed (r' := r') (.inr (Ne.symm ne))
    rw [ok'] at no
    contradiction

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
