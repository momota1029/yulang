import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputSourceWitness607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.InputExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key)
open PreHead.Ground

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def refEntry (f : File) (i : Nat) : Entry :=
  (I116.authoredEntryAt f i).getD ⟨0,0,⟨0,0⟩,seedImpl⟩

theorem actual_matching_source_supplies_the_original_child :
    ∃ child, readSoleOrdinaryChild checkRose.text.toByteArray 11 = some child :=
  original_ground_singleton_reference_supplies_a_computed_child
    (j := 4) (r := labelRole) (root := refEntry checkRose 7) (leaf := refEntry checkRose 5)
    (w := ⟨"a","Label","out",.named "rose"⟩) (n := "seed") (t := "one")
    (authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.1) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem actual_wrong_expected_source_supplies_the_original_child :
    ∃ child, readSoleOrdinaryChild wrongAzure.text.toByteArray 11 = some child :=
  original_ground_singleton_reference_supplies_a_computed_child
    (j := 4) (r := labelRole) (root := refEntry wrongAzure 7) (leaf := refEntry wrongAzure 5)
    (w := ⟨"a","Label","out",.named "azure"⟩) (n := "seed") (t := "one")
    (authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem actual_captured_output_source_supplies_the_original_child :
    ∃ child, readSoleOrdinaryChild releaseStone.text.toByteArray 11 = some child :=
  original_ground_singleton_reference_supplies_a_computed_child
    (j := 4) (r := labelRole) (root := refEntry releaseStone 7) (leaf := refEntry releaseStone 6)
    (w := ⟨"a","Label","out",.outVar "r"⟩) (n := "stone") (t := "pebble")
    (authored_scope_has_exact_range release_actual_canonical_grammar) release_call_at_11
    (by decide) (by decide) (by decide) (by decide) (by decide)

def HasOriginalLiteralInputs (f : File) (q : Nat) (c : Call) : Prop :=
  ∃ p ss out, rosterOriginal f.text.toByteArray q = some (p,ss) ∧
    ExactOriginalRoster f.text.toByteArray f q c p ss ∧
    readInputs f.text.toByteArray q = some out ∧ ExactLiteralInputs f.text.toByteArray f q c p out

theorem frozen_input_stage_applies_to_actual_match_mismatch_and_capture
    (fixed : ScopedOriginalLiteralInputs607) :
    HasOriginalLiteralInputs checkRose 11 seedCall ∧
    HasOriginalLiteralInputs wrongAzure 11 seedCall ∧
    HasOriginalLiteralInputs releaseStone 11 stoneCall := by
  have use {f : File} {q : Nat} {c : Call}
      (auth : AuthoredFile f.text.toByteArray f) (call : CallAt f q c)
      (existsChild : ∃ child, readSoleOrdinaryChild f.text.toByteArray q = some child) :
      HasOriginalLiteralInputs f q c := by
    obtain ⟨child,hit⟩ := existsChild
    obtain ⟨p,ss,out,roster,ex,ran,_,meaning⟩ := fixed _ _ _ _ _ auth call hit
    exact ⟨p,ss,out,roster,ex,ran,meaning⟩
  exact ⟨use (authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.1) rfl
      actual_matching_source_supplies_the_original_child,
    use (authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2) rfl
      actual_wrong_expected_source_supplies_the_original_child,
    use (authored_scope_has_exact_range release_actual_canonical_grammar) release_call_at_11
      actual_captured_output_source_supplies_the_original_child⟩

theorem proved_input_stage_applies_to_actual_match_mismatch_and_capture :
    HasOriginalLiteralInputs checkRose 11 seedCall ∧
    HasOriginalLiteralInputs wrongAzure 11 seedCall ∧
    HasOriginalLiteralInputs releaseStone 11 stoneCall :=
  frozen_input_stage_applies_to_actual_match_mismatch_and_capture
    unchanged_scoped_original_literal_inputs_hold

def literalInputsControls : IO Unit := do
  let some a := readInputs checkRose.text.toByteArray 11
    | throw (IO.userError "the original matching source did not recover both actual output sites")
  let some b := readInputs wrongAzure.text.toByteArray 11
    | throw (IO.userError "wrong expected output affected ordinary output ingredient availability")
  if a.child != b.child || a.produced != b.produced || a.writer != b.writer ||
    a.ctor != key 2 || a.writer.id != 58 || a.whereSite.id != 63 ||
    b.whereSite.id != a.whereSite.id || a.writer.mark.span.startByte != a.produced.id ||
    a.whereSite.mark.span.startByte != a.expected.id ||
    b.whereSite.mark.span.startByte != b.expected.id ||
    a.expected.rhs != .app (key 2) [] || b.expected.rhs != .app (key 3) [] then
    throw (IO.userError "physical sites or independent ordinary selections disagreed")
  if (readInputs ambiguous.text.toByteArray 12).isSome ||
    (readInputs inspectsRec.text.toByteArray 11).isSome ||
    (readInputs keepsRec.text.toByteArray 11).isSome ||
    (readInputs ⟨#[255]⟩ 11).isSome then
    throw (IO.userError "ambiguity, recursion, no demand, or invalid input emitted output ingredients")
  IO.println "PASS original matching/wrong-expected child is identical, both reserved token sites exact, and inactive sources stay unread"

#eval literalInputsControls
#print axioms original_ground_singleton_reference_supplies_a_computed_child
#print axioms unchanged_scoped_original_literal_inputs_hold
#print axioms frozen_input_stage_applies_to_actual_match_mismatch_and_capture
#print axioms proved_input_stage_applies_to_actual_match_mismatch_and_capture
#print axioms actual_matching_source_supplies_the_original_child
#print axioms actual_wrong_expected_source_supplies_the_original_child
#print axioms actual_captured_output_source_supplies_the_original_child

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.InputExamples
