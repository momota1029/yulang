import RejectedTerminal661
import Literal661
import Contrast661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Terminal661 I137Prefix661

def commentPrefix661 : String :=
  actualCommon661 ++ "my released = [grain::sprout].pack () /*\n"
def malformedText661 : String :=
  "my answer = ({slot: wind released}).render (if else)"

def variantEntry661 (left line : String) : OriginalFile :=
  ⟨"entry.yu",(left ++ line ++ "\n").toUTF8⟩
def variantBundle661 (left line : String) : List OriginalFile :=
  [variantEntry661 left line,I136.auditWinner,I136.auditBad]

private theorem variantSlices (left line : String) (nonempty : line ≠ "") :
    SlicesWritten (variantBundle661 left line) (literalSite661 "entry.yu" 21 left line)
      left line :=
  constructed_slices661 _ (variantEntry661 left line) 21 left line rfl rfl nonempty

/-- Exact authored open-block-comment mutation. In particular the old
terminal window is not used as an extra premise: *any* proposed static
diagnostic is rejected at the specified original occurrence. -/
theorem no_diagnostic_for_open_comment661 (ds : List MethodFault) :
    checkPilot661 (variantBundle661 commentPrefix661 auditedCallLine661)
      I136.auditSite651 (.staticRejected ds) = false := by
  have last : commentPrefix661.toList.getLast? = some '\n' := by
    unfold commentPrefix661
    rw [String.toList_append,List.getLast?_append]
    rfl
  apply rejects_bad_terminal661 _ _ _ _ _ (variantSlices _ _ (by decide)) rfl last
    (written_line_no_LF audited_call_source661) _ ds
  exact Or.inl ((same_position_opposite_boundary661 actualCommon661 actual_common_root661).2.1)

/-- Exact malformed terminal argument mutation. The existing original
prefix is valid; the original line cannot yield an admitted occurrence. -/
theorem no_diagnostic_for_malformed_argument661 (ds : List MethodFault) :
    checkPilot661 (variantBundle661 originalBefore661 malformedText661)
      I136.auditSite651 (.staticRejected ds) = false := by
  apply rejects_bad_terminal661 _ _ _ _ _ (variantSlices _ _ (by decide)) rfl actual_prefix661.1
    (by decide) _ ds
  exact Or.inr malformed_fixture_no_witness661

private theorem checked_from_run (files : List OriginalFile) (q : OriginalOccurrence) (o : Pilot650)
    (h : runPilot661 files q = some o) : checkPilot661 files q o = true := by
  unfold checkPilot661
  rw [h]
  exact decide_eq_true_eq.mpr rfl

private theorem no_run_from_false (files : List OriginalFile) (q : OriginalOccurrence) (o : Pilot650)
    (bad : checkPilot661 files q o = false) : runPilot661 files q ≠ some o := by
  intro h
  exact Bool.noConfusion (bad.symm.trans (checked_from_run files q o h))

/-- In addition to rejecting any submission, the executable entry point
cannot return a static diagnostic for either exact mutation. The clean
resolved route is deliberately untouched. -/
theorem no_static_return_exact_mutations661 :
    (∀ ds, runPilot661 (variantBundle661 commentPrefix661 auditedCallLine661)
        I136.auditSite651 ≠ some (.staticRejected ds)) ∧
    (∀ ds, runPilot661 (variantBundle661 originalBefore661 malformedText661)
        I136.auditSite651 ≠ some (.staticRejected ds)) :=
  ⟨fun ds => no_run_from_false _ _ _ (no_diagnostic_for_open_comment661 ds),
    fun ds => no_run_from_false _ _ _ (no_diagnostic_for_malformed_argument661 ds)⟩

theorem spaced_original_source661 :
    AtWritten (variantBundle661 originalBefore661
      "my answer  = ({slot: wind released}).render (cobalt::blue)")
      (literalSite661 "entry.yu" 21 originalBefore661
        "my answer  = ({slot: wind released}).render (cobalt::blue)") :=
  ⟨_,_,variantSlices _ _ (by decide),actual_prefix661,spaced_fixture_has_witness661⟩

#print axioms no_diagnostic_for_open_comment661
#print axioms no_diagnostic_for_malformed_argument661
#print axioms no_static_return_exact_mutations661
#print axioms spaced_original_source661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
