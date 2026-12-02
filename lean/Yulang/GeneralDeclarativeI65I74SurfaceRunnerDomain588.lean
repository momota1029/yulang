import Yulang.GeneralDeclarativeI65I74SurfaceRunnerNFR588

/-! The actual lower is not a filter for successful resolution.
It retains the physical problem even if no positive report is available. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588

open RawHandoff578 (atWrittenRoot old_source_context_after_unique_written_root)
open NominalWhere579.Snapshot581.EnumRoster586 RecursivePrincipal582.RootRouting584

theorem common_lowering_has_packet_iff_unique_written_method
    {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f) (ca : CallAt f q c) :
    (∃ p, lowerAuthoredFile588 f q = some p) ↔ ∃ root rn, RootRole f c root rn := by
  constructor
  · rintro ⟨p,ran⟩
    exact (common_lowered_packet_has_original_root_and_context sc ca ran).1
  · rintro ⟨root,rn,role⟩
    obtain ⟨p,st,lp,ep,ls,es⟩ :=
      Lower578.exact_lower_of_source sc ca (Emit574.executable_tape_has_every_original_field sc ca)
    have fromRoot := (old_source_context_after_unique_written_root ep es role).1
    have em : Emit574.emit f q = some (Emit574.emittedTape f q) := rfl
    exact ⟨⟨atWrittenRoot p st root,f,q⟩,by simp [lowerAuthoredFile588,sc,em,lp,ls,fromRoot]⟩

theorem no_independent_selection_rules_out_accepted_file_arm
    {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (no : ∀ sel, ¬ Selects f c sel) (r : SelectedReport) (w : SurfaceWire) :
    checkOriginalFile588 f q (.source r) (.source w) = false := by
  unfold checkOriginalFile588
  cases p : surfaceRunner588.lower f q with
  | none => rfl
  | some out =>
    cases ok : check surfaceRunner588 out (.source r) (.source w) with
    | false => exact ok
    | true =>
      obtain ⟨_,_,sel,orig,_⟩ := actual_surface_runner_source_sound sc ca p ok
      exact False.elim (no sel orig.1)

theorem different_original_report_or_wire_is_not_accepted_by_common_runner
    {f : File} {q : Nat} {c : Call} {p : Packet}
    {r r' : SelectedReport} {w w' : SurfaceWire} (ca : CallAt f q c)
    (lowered : surfaceRunner588.lower f q = some p)
    (atOrigins : p.original = f ∧ p.occurrence = q)
    (ok : check surfaceRunner588 p (.source r) (.source w) = true)
    (changed : r' ≠ r ∨ w' ≠ w) :
    checkOriginalFile588 f q (.source r') (.source w') = false := by
  unfold checkOriginalFile588
  rw [lowered]
  change check surfaceRunner588 p (.source r') (.source w') = false
  have atC : atStmt f q = some (.invocation c) := ca
  have eq (rep raw) : check surfaceRunner588 p (.source rep) (.source raw) =
      checkAuthoredFile588 f q rep raw := by
    simp [check,surfaceRunner588,atOrigins.1,atOrigins.2]
  rw [eq] at ok ⊢
  cases item : c.item.value with
  | variant name tag =>
    simp only [checkAuthoredFile588,atC,item] at ok ⊢
    obtain ⟨pack,ran⟩ := (enum_wire_gate_exact_all_finite_fields f q r w).mp ok
    cases newCheck : checkEnumPositiveWire588 f q r' w' with
    | false => rfl
    | true =>
      obtain ⟨pack',ran'⟩ := (enum_wire_gate_exact_all_finite_fields f q r' w').mp newCheck
      have same := Option.some.inj (ran'.symm.trans ran)
      exact False.elim (changed.elim
        (fun h => h (congrArg (fun x : WirePacket => x.2.1) same))
        (fun h => h (congrArg (fun x : WirePacket => x.2.2) same)))
  | recCall name arg =>
    simp only [checkAuthoredFile588,atC,item] at ok ⊢
    obtain ⟨pack,ran⟩ := (recursive_wire_checker_reads_all_and_only_made_fields f q r w).mp ok
    cases newCheck : checkRecursivePositiveWire f q r' w' with
    | false => rfl
    | true =>
      obtain ⟨pack',ran'⟩ := (recursive_wire_checker_reads_all_and_only_made_fields f q r' w').mp newCheck
      have same := Option.some.inj (ran'.symm.trans ran)
      exact False.elim (changed.elim
        (fun h => h (congrArg (fun x : WirePacket => x.2.1) same))
        (fun h => h (congrArg (fun x : WirePacket => x.2.2) same)))

/-- The public File entry supplies its own Packet before checking.
No caller-provided problem, registry, report proof, or typed source is trusted. -/
theorem checked_original_file_uses_its_exact_lowered_problem
    {f : File} {q : Nat} {c : Call} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (checked : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ out sel, surfaceRunner588.lower f q = some out ∧ SamePacket f q c out ∧
       ExactSelectedReport f c sel r.dictionary r ∧ ReadsProblem out.problem q r w ∧ ReadsMarks f c sel w := by
  unfold checkOriginalFile588 at checked
  cases got : surfaceRunner588.lower f q with
  | none => simp [got] at checked
  | some out =>
    have checked' : check surfaceRunner588 out (.source r) (.source w) = true := by
      simpa [got] using checked
    obtain ⟨source,problem,sel,report,marks⟩ := actual_surface_runner_source_sound sc ca got checked'
    exact ⟨out,sel,rfl,source,report,problem,marks⟩

theorem file_outside_the_written_scope_never_reaches_the_runner
    {f : File} {q : Nat} (outside : ¬ SyntaxScope f) (report : Report) (wire : Wire) :
    checkOriginalFile588 f q report wire = false := by
  simp [checkOriginalFile588,surfaceRunner588,lowerAuthoredFile588,outside]

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
