import Yulang.GeneralDeclarativeI65I74SurfaceRunnerCommon588

/-! Discharge the unchanged C570 A target. The source arm uses the
authored operand, not whether another arm happens to return true.
Statements about the physical problem are for packets from this lower. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588

open NominalWhere579.Snapshot581.EnumRoster586
open RecursivePrincipal582.RootRouting584
open Flat481 (FlatReport FlatWitness check_full_flat)

def checkAuthoredFile588 (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) : Bool :=
  match atStmt f q with
  | some (.invocation call) =>
    match call.item.value with
    | .variant .. => checkEnumPositiveWire588 f q r w
    | .recCall .. => checkRecursivePositiveWire f q r w
  | _ => false

def surfaceRunner588 : Runner :=
  ⟨lowerAuthoredFile588,fun p r w => checkAuthoredFile588 p.original p.occurrence r w⟩

theorem authored_file_gate_is_independent_source_sound
    {f : File} {q root : Nat} {c : Call} {rn : String} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (gate : checkAuthoredFile588 f q r w = true) :
    ∃ packet, lowerAuthoredFile588 f q = some packet ∧ SamePacket f q c packet ∧
      ReadsProblem packet.problem q r w ∧
      ∃ sel, ExactSelectedReport f c sel r.dictionary r ∧ ReadsMarks f c sel w := by
  have atC : atStmt f q = some (.invocation c) := ca
  cases spelling : c.item.value with
  | variant name tag =>
    have yes : checkEnumPositiveWire588 f q r w = true := by
      simpa [checkAuthoredFile588,atC,spelling] using gate
    obtain ⟨p,ran⟩ := (enum_wire_gate_exact_all_finite_fields f q r w).mp yes
    have orig := made_enum_wire_reads_original_selected_problem sc ca rt spelling ran
    have lower := enum_packet_is_the_common_lowered_packet sc ca rt orig
    obtain ⟨_,_,_,_,sel,_,_,_,_,_,_,_,same,report,problem,marks,_⟩ := orig
    exact ⟨p,lower,same,problem,sel,report,marks⟩
  | recCall name arg =>
    have yes : checkRecursivePositiveWire f q r w = true := by
      simpa [checkAuthoredFile588,atC,spelling] using gate
    obtain ⟨p,ran⟩ := (recursive_wire_checker_reads_all_and_only_made_fields f q r w).mp yes
    have orig := made_recursive_positive_packet_reads_its_original_source sc ca rt spelling ran
    have lower := recursive_packet_is_the_common_lowered_packet sc ca rt orig
    obtain ⟨_,_,_,_,j,_,_,_,_,_,_,_,same,report,problem,marks,_⟩ := orig
    exact ⟨p,lower,same,problem,⟨j,none⟩,report,marks⟩

theorem authored_file_gate_has_every_independent_positive_dictionary
    {f : File} {q : Nat} {c : Call} {d : CommonRoleOutermostResolver.Dictionary}
    (sc : SyntaxScope f) (ca : CallAt f q c) (inDict : SelectsDictionary f c d) :
    ∃ p r w, lowerAuthoredFile588 f q = some p ∧ r.dictionary = d ∧
      checkAuthoredFile588 f q r w = true := by
  have existsSel := inDict
  obtain ⟨sel,selected,_⟩ := existsSel
  obtain ⟨root,rn,rt⟩ := independent_selection_has_one_written_method588 selected
  have atC : atStmt f q = some (.invocation c) := ca
  cases spelling : c.item.value with
  | variant name tag =>
    obtain ⟨p,r,w,ran,eq,ok⟩ := every_independent_enum_dictionary_is_made_and_checked sc ca rt spelling inDict
    have orig := made_enum_wire_reads_original_selected_problem sc ca rt spelling ran
    exact ⟨p,r,w,enum_packet_is_the_common_lowered_packet sc ca rt orig,eq,
      by simp [checkAuthoredFile588,atC,spelling,ok]⟩
  | recCall name arg =>
    obtain ⟨p,r,w,ran,eq,ok⟩ := every_independent_positive_recursive_dictionary_is_made_and_checked sc ca rt spelling inDict
    have orig := made_recursive_positive_packet_reads_its_original_source sc ca rt spelling ran
    exact ⟨p,r,w,recursive_packet_is_the_common_lowered_packet sc ca rt orig,eq,
      by simp [checkAuthoredFile588,atC,spelling,ok]⟩

theorem actual_surface_runner_source_sound
    {f : File} {q : Nat} {c : Call} {p : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (got : surfaceRunner588.lower f q = some p)
    (ok : check surfaceRunner588 p (.source r) (.source w) = true) :
    SamePacket f q c p ∧ ReadsProblem p.problem q r w ∧
      ∃ sel, ExactSelectedReport f c sel r.dictionary r ∧ ReadsMarks f c sel w := by
  obtain ⟨⟨root,rn,rt⟩,same⟩ := common_lowered_packet_has_original_root_and_context sc ca got
  have yes : checkAuthoredFile588 f q r w = true := by
    simpa [check,surfaceRunner588,same.1,same.2.1] using ok
  obtain ⟨p',got',source,reads,select⟩ := authored_file_gate_is_independent_source_sound sc ca rt yes
  have eq := Option.some.inj (got'.symm.trans got)
  subst p'
  exact ⟨source,reads,select⟩

theorem unchanged_surface_no_false_rejection_A_holds : SurfaceNoFalseRejectionA570 := by
  refine ⟨surfaceRunner588,?_,?_⟩
  · intro f q c p r w sc ca got yes
    exact actual_surface_runner_source_sound sc ca got yes
  · intro f q c d sc ca ind
    obtain ⟨p,r,w,got,dict,yes⟩ := authored_file_gate_has_every_independent_positive_dictionary sc ca ind
    obtain ⟨_,same⟩ := common_lowered_packet_has_original_root_and_context sc ca got
    have ok : check surfaceRunner588 p (.source r) (.source w) = true := by
      simpa [check,surfaceRunner588,same.1,same.2.1] using yes
    obtain ⟨same,problem,sel,rep,marks⟩ := actual_surface_runner_source_sound sc ca got ok
    exact ⟨p,sel,r,w,got,same,dict ▸ rep,problem,marks,ok⟩

theorem legacy_arm_is_the_same_flat_checker (out : Packet) (r : FlatReport) (w : FlatWitness) :
    check surfaceRunner588 out (.legacy r) (.legacy w) = check_full_flat out.problem r w := rfl

theorem mixed_arms_still_return_false (out : Packet) (r : SelectedReport) (w : SurfaceWire)
    (oldR : FlatReport) (oldW : FlatWitness) :
    check surfaceRunner588 out (.legacy oldR) (.source w) = false ∧
      check surfaceRunner588 out (.source r) (.legacy oldW) = false := ⟨rfl,rfl⟩

/-- Entry for callers with a File rather than a manually constructed Packet. -/
def checkOriginalFile588 (f : File) (q : Nat) (r : Report) (w : Wire) : Bool :=
  match surfaceRunner588.lower f q with
  | some p => check surfaceRunner588 p r w
  | none => false

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
