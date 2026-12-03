import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectCandidates604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGates604

/-! Independent supporting order and truth-mark facts, stated without
asserting the original runner's frozen end-to-end source proposition. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open S5

abbrev HeadCoordinate := Nat × Nat × ExpectedHead

private theorem known_row_ordinals_imply_strict_order
    {rows : List S3.TypedRow} (start : Nat)
    (fixed : ∀ j r, rows[j]? = some r → r.ordinal = start+j) :
    rows.Pairwise (fun x y => x.ordinal < y.ordinal) := by
  induction rows generalizing start with
  | nil => exact .nil
  | cons a as ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (start+1) ?_⟩
    · intro r hit
      obtain ⟨j,atRow⟩ := List.mem_iff_getElem?.mp hit
      have here := fixed 0 a rfl
      have later := fixed (j+1) r (by simpa using atRow)
      omega
    · intro j r atRow
      have later := fixed (j+1) r (by simpa using atRow)
      omega

private theorem emitted_child_head_retains_its_row_ordinal
    {role : Nat} {row : S3.TypedRow} {out : HeadCoordinate}
    (hit : (if row.declaration.role == role then
      (headPattern row.declaration.head).map (fun h => (row.source,row.ordinal,h))
      else none) = some out) : out.2.1 = row.ordinal := by
  by_cases same : row.declaration.role = role
  · cases head : headPattern row.declaration.head with
    | none => simp [same,head] at hit
    | some h =>
      have eq : (row.source,row.ordinal,h) = out := by simpa [same,head] using hit
      exact congrArg (fun (t : HeadCoordinate) => t.2.1) eq.symm
  · simp [same] at hit

private theorem filtering_matches_keeps_strict_ordinal_order
    {rows : List S3.TypedRow} (role : Nat)
    (ordered : rows.Pairwise (fun x y => x.ordinal < y.ordinal)) :
    (collectChildHeads rows role).Pairwise (fun a b => a.2.1 < b.2.1) := by
  induction rows with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have tail := ih rest
    unfold collectChildHeads at tail ⊢
    rw [List.filterMap_cons]
    split
    · exact tail
    · rename_i emitted ran
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro later inTail
      obtain ⟨r,mem,hit⟩ := List.mem_filterMap.mp inTail
      rw [emitted_child_head_retains_its_row_ordinal ran,emitted_child_head_retains_its_row_ordinal hit]
      exact first r mem

theorem typed_child_attempts_preserve_strict_original_ordinal_order
    {f : File} {rows : List S3.TypedRow} (table : S3.ExactTable f rows) (role : Nat) :
    (collectChildHeads rows role).Pairwise (fun a b => a.2.1 < b.2.1) := by
  apply filtering_matches_keeps_strict_ordinal_order
  apply known_row_ordinals_imply_strict_order 0
  intro j r hit
  simpa using exact_typed_row_has_storage_ordinal table hit

theorem local_comparison_has_the_unique_boolean_truth_mark
    (outer : OuterRead) (a : Attempt) :
    CorrectMark outer a ↔ a.affirmed = compareOuter outer a.expected := by
  rw [CorrectMark,← ordinary_comparison_uses_only_the_expected_nominal_constructor]
  cases a.affirmed <;> cases compareOuter outer a.expected <;> simp

theorem computed_child_marks_preserve_every_head_and_its_source_order
    {f : File} {rows : List S3.TypedRow} (table : S3.ExactTable f rows)
    (role : Nat) (outer : OuterRead) :
    ((collectChildHeads rows role).map (fun (i,j,h) =>
      (⟨i,j,h,compareOuter outer h⟩ : Attempt))).Pairwise
      (fun a b => a.implOrdinal < b.implOrdinal) := by
  rw [List.pairwise_map]
  exact typed_child_attempts_preserve_strict_original_ordinal_order table role

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
