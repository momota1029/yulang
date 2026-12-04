import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedHeaders631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiLocalGap631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 350000


def rows : List String := file.rows.map Row2.emit
def calls : String := file.producer.emit ++ "\n" ++ file.consumer.emit
def blocks : List String := rows ++ [file.recursion.emit,calls]

theorem ordinary_block_clean {s : String} (h : s ∈ rows) : CleanBlock622 s.toList := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact actual_block_clean r hr

theorem callsClean : CleanLines623 [file.producer.emit,file.consumer.emit] :=
  cleanListFromPointFacts _ (by decide +kernel)

theorem recurClean : CleanLines623 [file.recursion.emit] :=
  cleanListFromPointFacts _ (by decide +kernel)

theorem blockClean {s : String} (h : s ∈ blocks) : CleanBlock622 s.toList := by
  simp only [blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | rfl | rfl
  · exact ordinary_block_clean h
  · have h := cleanBlock_of_lines623 [file.recursion.emit] recurClean
    rw [String.intercalate_singleton] at h
    exact h
  · have h := cleanBlock_of_lines623 [file.producer.emit,file.consumer.emit] callsClean
    rw [String.intercalate_cons_cons,String.intercalate_singleton] at h
    simpa only [calls,String.append_assoc] using h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
