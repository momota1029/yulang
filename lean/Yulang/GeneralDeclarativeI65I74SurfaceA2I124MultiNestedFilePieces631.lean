import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedFileFraming631
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
set_option maxRecDepth 9000
set_option maxHeartbeats 450000

theorem multi_headers : rows.filter declaresMulti = [viewer.emit] :=
  header_screen_gets_only_viewer

theorem mapM_none_of_member {α β : Type} (f : α → Option β) {x : α} {l : List α}
    (h : x ∈ l) (bad : f x = none) : l.mapM f = none := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [List.mapM_cons,bad]
    · cases ha : f a <;> simp [List.mapM_cons,ha,ih hm]

theorem bad_in_rows : other.emit ∈ rows := by
  apply List.mem_map.mpr
  exact ⟨.impl other,by simp [file,Fixtures.file],rfl⟩

theorem nested_row_is_lost : parseRow2 ["Visit"] other.emit = none := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
