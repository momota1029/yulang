import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cleanListFromPointFacts (xs : List String)
    (truth : xs.all (fun s => (!s.toList.isEmpty) && !s.toList.contains '\n') = true) :
    CleanLines623 xs := by
  intro s hs
  have h := List.all_eq_true.mp truth s hs
  have hh : s.toList ≠ [] ∧ '\n' ∉ s.toList := by
    simpa [List.contains_iff_mem] using h
  exact ⟨fun e => hh.1 (by simp [e]),hh.2⟩

def physicalLines : Row2 → List String
  | .legacy d =>
    match d with
    | .enum n t => [(Decl629.enum n t).emit]
    | .role r => r.lines
    | .impl d => d.lines
  | .role r => [r.header] ++ r.declaration.types.map typeLine ++ [r.signature] ++
      r.declaration.defaultBody.toList.map (if r.arity = 2 then multiBodyLine else bodyLine)
  | .impl d => [d.header] ++ d.wheres.map Where2.emit ++ d.outputs.map outLine ++ d.body.toList.map multiBodyLine

theorem physicalLines_emit (r : Row2) : String.intercalate "\n" (physicalLines r) = r.emit := by
  cases r with
  | legacy d => cases d <;> simp [physicalLines,Row2.emit,Decl629.emit]
  | role r => rfl
  | impl d => rfl

theorem physicalLines_nonempty (r : Row2) : physicalLines r ≠ [] := by
  cases r with
  | legacy d => cases d <;> simp [physicalLines,Role629.lines,Impl629.lines]
  | role r => simp [physicalLines]
  | impl d => simp [physicalLines]

private theorem physicalLines_each (r : Row2) (hr : r ∈ file.rows) :
    (physicalLines r).all (fun s => (!s.toList.isEmpty) && !s.toList.contains '\n') = true := by
  change r ∈ [.legacy (.enum "seed" "one"), .legacy (.enum "stone" "one"),
    .legacy (.enum "rose" "one"), .legacy (.enum "azure" "one"),
    .legacy (.role Fixtures.leftRole), .legacy (.role Fixtures.rightRole),
    .legacy (.role (Fixtures.pairRole true)), .legacy (.impl Fixtures.stone),
    .legacy (.impl (Fixtures.leftImpl true)), .legacy (.impl (Fixtures.rightImpl true)),
    .legacy (.impl (Fixtures.pairImpl true)), .role viewer,.impl good,.impl other] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem actual_block_clean (r : Row2) (hr : r ∈ file.rows) : CleanBlock622 r.emit.toList := by
  rw [← physicalLines_emit r]
  exact cleanBlock_of_lines623 _ (cleanListFromPointFacts _ (physicalLines_each r hr))

theorem actual_block_splits (r : Row2) (hr : r ∈ file.rows) :
    splitAll r.emit "\n" = physicalLines r := by
  rw [← physicalLines_emit r]
  exact split_lf_lines623 _ (physicalLines_nonempty r) (cleanListFromPointFacts _ (physicalLines_each r hr))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
