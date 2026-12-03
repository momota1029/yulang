import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Goal600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1 S1.File596

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def observed (r : TypedRow) : Nat × Nat × Nat × Nat × List Nat × List Nat × List Nat × List Nat × List Nat :=
  let d := r.declaration
  (r.source,r.ordinal,d.id,d.role,d.inputNames,d.outputNames,
   d.requirements.map GeneralDeclarations.Clause.id,
   d.requirements.flatMap (fun c => c.outputs.map GeneralDeclarations.Equation.id),
   d.associated.map GeneralDeclarations.Equation.id)

def seedRows (f : File) := (lowerOriginal f.text.toByteArray).map (List.map observed)

private theorem seedRows_from_scope (f : File) (scope : SyntaxScope f) :
    seedRows f = (typedRows f).map (List.map observed) := by
  unfold seedRows lowerOriginal
  rw [(original_file_decoder_iff_actual_written_file _ _).mpr (authored_scope_has_exact_range scope)]
  rfl

theorem actual_seed_table_and_outputless_keep :
    seedRows positive = some
      [(5,0,21,20,[],[],[],[],[166]),(6,1,22,20,[],[],[],[],[232]),
       (7,2,23,20,[23],[24],[293],[315],[334]),(9,3,25,24,[25],[],[],[],[])] := by
  rw [seedRows_from_scope _ positive_actual_canonical_grammar]
  rfl

theorem both_literal_expectations_are_typed_before_selection :
    seedRows checkRose = some
      [(5,0,21,20,[],[],[],[],[166]),(6,1,22,20,[],[],[],[],[232]),
       (7,2,23,20,[23],[],[293],[315],[336]),(9,3,25,24,[25],[],[],[],[])] ∧
    seedRows wrongAzure = some
      [(5,0,21,20,[],[],[],[],[166]),(6,1,22,20,[],[],[],[],[232]),
       (7,2,23,20,[23],[],[293],[315],[337]),(9,3,25,24,[25],[],[],[],[])] := by
  constructor
  · rw [seedRows_from_scope _ literal_match_and_mismatch_stay_in_scope.1]
    rfl
  · rw [seedRows_from_scope _ literal_match_and_mismatch_stay_in_scope.2]
    rfl

theorem actual_ambiguity_does_not_drop_declarations :
    (seedRows ambiguous).map (List.map fun p => (p.1,p.2.1)) =
      some [(5,0),(6,1),(7,2),(8,3),(10,4)] := by
  rw [seedRows_from_scope _ input_rivals_with_different_output_stay_in_scope]
  rfl

theorem actual_seed_is_original_file : AuthoredFile positive.text.toByteArray positive :=
  authored_scope_has_exact_range positive_actual_canonical_grammar

theorem actual_wrong_literal_is_original_file : AuthoredFile wrongAzure.text.toByteArray wrongAzure :=
  authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2

theorem fixed_goal_applies_to_real_seed_and_wrong_expected_output
    (goal : ScopedS3OriginalDeclarationLowering600) :
    (∃ rows, lowerOriginal positive.text.toByteArray = some rows ∧ ExactTable positive rows ∧
      ∃ row, rows[2]? = some row ∧ row.declaration.outputNames = [24]) ∧
    (∃ rows, lowerOriginal wrongAzure.text.toByteArray = some rows ∧ ExactTable wrongAzure rows ∧
      ∃ row, rows[2]? = some row ∧ row.declaration.outputNames = []) := by
  obtain ⟨good,known,exactGood⟩ := goal _ _ actual_seed_is_original_file
  obtain ⟨bad,alsoKnown,exactBad⟩ := goal _ _ actual_wrong_literal_is_original_file
  have gr := actual_seed_table_and_outputless_keep
  have br := both_literal_expectations_are_typed_before_selection.2
  unfold seedRows at gr br
  rw [known] at gr
  rw [alsoKnown] at br
  have getGood := congrArg (fun x : List _ => x[2]?) (Option.some.inj gr)
  have getBad := congrArg (fun x : List _ => x[2]?) (Option.some.inj br)
  simp only [List.getElem?_map] at getGood getBad
  refine ⟨⟨good,known,exactGood,?_⟩,⟨bad,alsoKnown,exactBad,?_⟩⟩
  · obtain ⟨row,atRow,h⟩ := Option.map_eq_some_iff.mp getGood
    exact ⟨row,atRow,congrArg (fun x => x.2.2.2.2.2.1) h⟩
  · obtain ⟨row,atRow,h⟩ := Option.map_eq_some_iff.mp getBad
    exact ⟨row,atRow,congrArg (fun x => x.2.2.2.2.2.1) h⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Examples
