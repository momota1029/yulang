import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputCompare607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputSourceWitness607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.WriteExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open SurfaceA1Goal570 (key)

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

def positionalEntry (f : File) (i : Nat) : Entry :=
  (I116.authoredEntryAt f i).getD ⟨0,0,⟨0,0⟩,seedImpl⟩

theorem actual_captured_source_has_a_formally_fitted_post_write :
    ∃ p ss posted result, rosterOriginal releaseStone.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster releaseStone.text.toByteArray releaseStone 11 stoneCall p ss ∧
      readAfterWrite releaseStone.text.toByteArray 11 = some (posted,result) ∧
      ExactPostedLiteral releaseStone.text.toByteArray releaseStone 11 stoneCall p posted ∧
      ExactOutputReadback releaseStone p posted result := by
  have auth := authored_scope_has_exact_range release_actual_canonical_grammar
  obtain ⟨child,actual⟩ := original_ground_singleton_reference_supplies_a_computed_child
    (j := 4) (r := labelRole) (root := positionalEntry releaseStone 7)
    (leaf := positionalEntry releaseStone 6) (w := ⟨"a","Label","out",.outVar "r"⟩)
    (n := "stone") (t := "pebble") auth release_call_at_11
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p,ss,post,result,roster,exactRoster,ran,_,fitted,meaning⟩ :=
    original_call_compares_only_its_actual_post_write_value auth release_call_at_11 actual
  exact ⟨p,ss,post,result,roster,exactRoster,ran,fitted,meaning⟩

def afterWriteControls : IO Unit := do
  let some (a,.closed w₁ e₁ true) := readAfterWrite checkRose.text.toByteArray 11
    | throw (IO.userError "the matching source did not agree after the written row")
  let some (b,.closed w₂ e₂ false) := readAfterWrite wrongAzure.text.toByteArray 11
    | throw (IO.userError "wrong expected output did not disagree after the same row")
  if a.input.child != b.input.child || a.rawAddress != 3 || b.rawAddress != a.rawAddress ||
    a.outputSlot != 58 || b.outputSlot != a.outputSlot ||
    a.writerOwner != 5 || b.writerOwner != a.writerOwner ||
    a.writerOrdinal != 0 || b.writerOrdinal != a.writerOrdinal ||
    a.tokenStart != a.input.produced.id || b.tokenStart != a.tokenStart ||
    w₁ != key 2 || e₁ != key 2 || w₂ != w₁ || e₂ != key 3 then
    throw (IO.userError "literal mismatch changed the physical child write or actual value")
  let some (p,.pendingCapture binder value) := readAfterWrite releaseStone.text.toByteArray 11
    | throw (IO.userError "the captured output was mishandled")
  if p.writerOwner != 6 || p.outputSlot != 60 || p.rawAddress != 3 ||
    p.postCtor != key 3 || value != key 3 || binder != key 7 + 1 ||
    binder == p.input.whereSite.id then
    throw (IO.userError "a pending binder was identified with a raw reservation or lost its literal")
  if (readAfterWrite ambiguous.text.toByteArray 12).isSome ||
    (readAfterWrite keepsRec.text.toByteArray 11).isSome ||
    (readAfterWrite inspectsRec.text.toByteArray 11).isSome ||
    (readAfterWrite ⟨#[255]⟩ 11).isSome then
    throw (IO.userError "an inactive original path reported a post-write value")
  IO.println "PASS same original child row is appended before named match/mismatch; separate pending capture and inactive controls"

#eval afterWriteControls

#print axioms literal_overwrite_keeps_every_other_input_and_all_rows
#print axioms literal_overwrite_models_the_actual_appended_graph
#print axioms appended_literal_is_read_at_the_actual_last_raw_address
#print axioms unchanged_scoped_original_posted_literal_holds
#print axioms the_original_post_write_readback_is_exact
#print axioms original_call_compares_only_its_actual_post_write_value
#print axioms actual_captured_source_has_a_formally_fitted_post_write

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.WriteExamples
