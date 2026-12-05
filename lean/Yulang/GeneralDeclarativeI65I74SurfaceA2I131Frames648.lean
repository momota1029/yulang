import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Windows648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

/-- Two clean, nonempty block lists with the same emitted UTF-8 have
the same written block spelling, without trusting a row ordinal. -/
theorem clean_partition_unique648 (l r : List String) (nl : l ≠ []) (nr : r ≠ [])
    (cl : ∀ s ∈ l, CleanBlock622 s.toList) (cr : ∀ s ∈ r, CleanBlock622 s.toList)
    (same : (String.intercalate "\n\n" l ++ "\n").toUTF8 =
      (String.intercalate "\n\n" r ++ "\n").toUTF8) :
    l = r := by
  have e : String.intercalate "\n\n" l ++ "\n" =
      String.intercalate "\n\n" r ++ "\n" := by
    simpa only [String.toUTF8_eq_toByteArray,String.toByteArray_inj] using same
  have b := (String.append_left_inj "\n").mp e
  calc
    l = splitAll (String.intercalate "\n\n" l) "\n\n" := (split_all_good_blocks622 l nl cl).symm
    _ = splitAll (String.intercalate "\n\n" r) "\n\n" := by rw [b]
    _ = r := split_all_good_blocks622 r nr cr

/-- The internal byte index of an authored declaration agrees with
the sum of the preceding block lengths after exact partition matching. -/
theorem prefix_sum_of_matching_text648 (before : List PackedBlock) (rows : List Row2)
    (spell : before.map PackedBlock.text = rows.map Row2.emit) :
    packBytePrefix648 before = (rows.map (fun r => r.emit.utf8ByteSize+2)).sum := by
  have eq : (before.map (fun b => b.text.utf8ByteSize+2)).sum =
      (rows.map (fun r => r.emit.utf8ByteSize+2)).sum := by
    have h := congrArg (fun (xs : List String) => (xs.map (fun s => s.utf8ByteSize+2)).sum) spell
    simpa only [List.map_map,Function.comp_def] using h
  have e : packBytePrefix648 before = (before.map (fun b => b.text.utf8ByteSize+2)).sum := by
    clear eq spell rows
    induction before with
    | nil => rfl
    | cons x xs ih => simp [packBytePrefix648,ih]
  exact e.trans eq

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
