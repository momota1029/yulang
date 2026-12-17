import Yulang.MethodStability

/-!
# Cost of rebuilding after method selection

A new edge replaces one pending use. Hence the sum of the number
of edges and the number of pending uses is conserved. The resolver
rebuilds the partition only after a nonempty batch of selections.
The bound is per partition *and* over all rebuilds. Lookup, type
checking and reading or constructing the edges are separate costs.
-/
namespace Yulang.UnifiedInference.SccProjection.MethodWave

open Publication (Ready)
open Partition (Output Verified)
open Local (arcCount)

variable {g f : Graph} {ss : List Site} {p r : List Nat} {m k : Nat}

private theorem append_one (g : Graph) {i : Nat} (hi : i < g.size) (j : Nat) :
    arcCount (g.modify i (· ++ [j])) = arcCount g + 1 := by
  have lt : i < g.toList.length := by simpa using hi
  have old := List.take_append_drop (i+1) g.toList
  rw [List.take_succ_eq_append_getElem lt,List.append_assoc,List.singleton_append] at old
  have oldSum := congrArg (fun xs => (xs.map List.length).sum) old
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at oldSum
  rw [arcCount,arcCount,Array.toList_modify,List.modify_eq_take_cons_drop lt]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,
    List.length_singleton]
  omega

theorem conserved (ok : legal g ss) :
    arcCount (applyAll g ss) + (remaining ss).length =
    arcCount g + (pending ss).length := by
  induction ss generalizing g with
  | nil => rfl
  | cons s rest ih =>
    have start := (ok _ (.head _)).1
    have after : legal (applyOne g s) rest := by
      intro t mem
      simpa using ok t (.tail _ mem)
    have eq := ih after
    rcases s with ⟨src,_|dst⟩
    · simp [applyAll,remaining,pending,applyOne] at eq ⊢
      omega
    · change src < g.size at start
      simp [applyAll,remaining,pending,applyOne,append_one g start] at eq ⊢
      omega

def Progress (ss : List Site) := ∃ s ∈ ss, s.callee.isSome

theorem progress_iff : Progress ss ↔ (remaining ss).length < (pending ss).length := by
  simp [Progress,remaining,pending,List.length_filter_lt_length_iff_exists,Option.isSome_iff_ne_none]

/-- The last partition is counted even on a failed lookup. -/
inductive Rebuild : Graph → List Nat → Graph → List Nat → Nat → Nat → Prop where
  | stop {g p n o} (run : Partition.Run g p n o) : Rebuild g p g p 1 n
  | again {g ss f r n o k m}
      (run : Partition.Run g (pending ss) n o)
      (ok : legal g ss) (hit : Progress ss)
      (rest : Rebuild (applyAll g ss) (remaining ss) f r k m) :
      Rebuild g (pending ss) f r (k+1) (n+m)

def per (g : Graph) (p : List Nat) := 10 * g.size + 5 * (arcCount g + p.length)

theorem total (valid : Bounded g) (hp : ∀ i ∈ p, i < g.size)
    (run : Rebuild g p f r k m) :
    Later g p f r ∧ Bounded f ∧ arcCount f + r.length = arcCount g + p.length ∧
    k ≤ p.length+1 ∧ m ≤ k * per g p := by
  induction run with
  | stop h =>
    have cost := (Partition.guarantee valid hp h).2
    refine ⟨⟨rfl,List.Subset.refl _,fun _ _ => rfl⟩,valid,rfl,by omega,?_⟩
    rw [Nat.one_mul,per];omega
  | @again g ss f r n o k m run ok hit _ ih =>
    obtain ⟨later,good,sizeEq,limit,amount⟩ :=
      ih (bounded ok valid) (fun _ mem => by rw [size]; exact hp _ (remains mem))
    have cost := (Partition.guarantee valid hp run).2
    have eq := conserved ok
    have smaller := progress_iff.mp hit
    refine ⟨(wave ok).trans later,good,sizeEq.trans eq,by omega,?_⟩
    rw [per,size,eq] at amount
    rw [Nat.succ_mul,per]
    omega

end Yulang.UnifiedInference.SccProjection.MethodWave
