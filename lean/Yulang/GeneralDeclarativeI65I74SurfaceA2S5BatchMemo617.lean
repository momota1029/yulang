import Yulang.GeneralDeclarativeI65I74SurfaceA2S5BatchGates617

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617
open SurfaceA2Goal594 Packet609

def readMemoIndex {α : Type} (entries : List (Nat × α)) (q : Nat) : Option α :=
  (entries.find? fun pair => pair.1 == q).map Prod.snd

theorem memoized_source_index_keeps_its_exact_value
    {α : Type} (f : Nat → α) (indices : List Nat) (q : Nat) (h : q ∈ indices) :
    readMemoIndex (indices.map (fun i => (i,f i))) q = some (f q) := by
  induction indices with
  | nil => simp at h
  | cons i is ih =>
    by_cases hi : i = q
    · subst i
      simp [readMemoIndex]
    · have ht : q ∈ is := by
        rcases List.mem_cons.mp h with h' | h'
        · exact (hi h'.symm).elim
        · exact h'
      simpa [readMemoIndex,hi] using ih ht

def evalBatchDistinct617 (b : ByteArray) (qs : List Nat) : List (Option (Report × I116.FileWire)) :=
  match buildSharedInput b with
  | none => qs.map fun _ => none
  | some x =>
    let cache := qs.eraseDups.map fun q => (q,evalAt x q)
    qs.map fun q => (readMemoIndex cache q).getD none

theorem memoized_batch_preserves_every_position_even_when_repeated_or_missing
    (b : ByteArray) (qs : List Nat) :
    evalBatchDistinct617 b qs = evalBatch617 b qs := by
  cases hs : buildSharedInput b with
  | none => simp [evalBatchDistinct617,evalBatch617,hs]
  | some x =>
    simp only [evalBatchDistinct617,evalBatch617,hs]
    apply List.map_congr_left
    intro q h
    have he : q ∈ qs.eraseDups := List.mem_eraseDups.mpr h
    rw [memoized_source_index_keeps_its_exact_value (evalAt x) _ q he]
    rfl

theorem memoized_batch_is_exactly_the_original_one_call_map
    (b : ByteArray) (qs : List Nat) :
    evalBatchDistinct617 b qs = qs.map (RosterShare616.evalSourceRoster616 b) :=
  (memoized_batch_preserves_every_position_even_when_repeated_or_missing b qs).trans
    (batch_preserves_order_duplicates_and_failures_for_every_original_byte_list b qs)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.memoized_source_index_keeps_its_exact_value
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.memoized_batch_preserves_every_position_even_when_repeated_or_missing
