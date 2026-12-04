import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedFrame631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option linter.unusedSimpArgs false
set_option maxRecDepth 9000
set_option maxHeartbeats 2300000

private def multiHeaderRow : Row2 → Bool
  | .role _ => true
  | _ => false

private theorem header_in_original (r : Row2) (hr : r ∈ file.rows) :
    declaresMulti r.emit = multiHeaderRow r := by
  rw [declaresMulti,actual_block_splits r hr]
  change r ∈ [.legacy (.enum "seed" "one"), .legacy (.enum "stone" "one"),
    .legacy (.enum "rose" "one"), .legacy (.enum "azure" "one"),
    .legacy (.role Fixtures.leftRole), .legacy (.role Fixtures.rightRole),
    .legacy (.role (Fixtures.pairRole true)), .legacy (.impl Fixtures.stone),
    .legacy (.impl (Fixtures.leftImpl true)), .legacy (.impl (Fixtures.rightImpl true)),
    .legacy (.impl (Fixtures.pairImpl true)), .role viewer,.impl good,.impl other] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem filter_map_on_members {α β : Type} (g : α → β) (x : β → Bool)
    (y : α → Bool) (xs : List α) (on : ∀ a ∈ xs,x (g a) = y a) :
    (xs.map g).filter x = (xs.filter y).map g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.filter_cons,on a List.mem_cons_self]
    have t := ih (fun b hb => on b (List.mem_cons_of_mem _ hb))
    cases y a <;> simp [t]

theorem header_screen_gets_only_viewer : (file.rows.map Row2.emit).filter declaresMulti = [viewer.emit] := by
  rw [filter_map_on_members _ _ multiHeaderRow _ header_in_original]
  rfl

theorem multi_role_header_reads :
    (do
      let h::tail := splitAll viewer.emit "\n" | none
      let r ← parseRole2 h tail
      return r.declaration.name) = some "Visit" := by
  have hm : Row2.role viewer ∈ file.rows := by simp [file,Fixtures.file]
  change (do
    let h::tail := splitAll (Row2.emit (.role viewer)) "\n" | none
    let r ← parseRole2 h tail
    return r.declaration.name) = _
  rw [actual_block_splits _ hm]
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
