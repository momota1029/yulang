import Yulang.UpperDelta

/-!
# Propagation after inserting supplier edges

A completed table on the old graph can replace the original seed table
when graph growth preserves its vertices and edges. Running the new graph
from that table only needs the senders of the added edges on the initial
stack. The final table is compared to solving from the original seeds.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.Delta

open Region (Lower)
open History (Normal)
open Rust (Loop)

variable {f g : Graph} {seed : Nat → Cap} {work : List Nat}

/-- Every old path is still a path after insertion. Parallel edges and
the order of the adjacency lists do not matter. -/
structure Growth (f g : Graph) : Prop where
  size : f.size = g.size
  kept : ∀ i j, j ∈ next f i → j ∈ next g i

theorem Growth.bounded (h : Growth f g) (ok : Bounded g) : Bounded f := by
  intro i j edge
  rw [h.size]
  exact ok (h.kept i j edge)

theorem Growth.path (h : Growth f g) {i j : Nat} (p : Path f i j) : Path g i j := by
  induction p with
  | start => exact .start
  | step _ edge ih => exact .step ih (h.kept _ _ edge)

/-- A test of an old cap expands to the original demands at its old
ancestors. Concatenating that old path with a new one cannot introduce
a demand that was absent in the new graph. -/
theorem extension_iff (ok : Bounded g) (h : Growth f g)
    (seed : Nat → Cap) (j : Nat) (t : Option Lower.Tag) :
    Allows ((solve g (solve f seed).read).read j) t ↔ Allows ((solve g seed).read j) t := by
  rw [solve_iff ok, solve_iff ok]
  constructor
  · intro warm i hi p
    exact (solve_iff (h.bounded ok) seed i t).mp (warm i hi p) i
      (by rw [h.size]; exact hi) .start
  · intro cold i _ p
    apply (solve_iff (h.bounded ok) seed i t).mpr
    intro k hk q
    rw [h.size] at hk
    exact cold k hk ((h.path q).trans p)

theorem solved (ok : Bounded g) (normal : ∀ i, i < g.size → Normal (seed i)) :
    Settled g (solve g seed) := by
  obtain ⟨p,e,run,_,_⟩ := linear ok (all_low g seed)
  obtain ⟨_,loop,_,_⟩ := (Rust.loop_iff p e).mp run
  exact full ok normal loop

/-- Canonical seeds give equality of the actual stored masks and both
empty final stacks, in addition to the observable equivalence above. -/
theorem extension_eq (ok : Bounded g) (h : Growth f g)
    (normal : ∀ i, i < g.size → Normal (seed i)) :
    solve g (solve f seed).read = solve g seed := by
  have old := solved (h.bounded ok) (seed := seed) (by rw [h.size]; exact normal)
  have warm := solved ok (seed := (solve f seed).read) (fun i _ => old.normal i)
  have cold := solved ok normal
  let a := solve g (solve f seed).read
  let b := solve g seed
  change State.mk a.table a.work = State.mk b.table b.work
  refine congr (congrArg State.mk ?_) (warm.done.trans cold.done.symm)
  apply Array.ext (warm.size.trans cold.size.symm)
  intro i hi hi'
  have eq := History.same_cap (warm.normal i) (cold.normal i) (extension_iff ok h seed i)
  simpa only [State.read,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',
    Option.getD_some] using eq

/-- The caller may supply the edit log directly. It may contain repeats
and may skip new senders with no old cap. -/
theorem resume_extension (ok : Bounded g) (h : Growth f g)
    (normal : ∀ i, i < g.size → Normal (seed i))
    (bounded : ∀ i ∈ work, i < g.size)
    (cover : ∀ i j, j ∈ next g i → j ∉ next f i →
      (solve f seed).read i ≠ none → i ∈ work) :
    (∃ visits, Loop g ⟨(solve f seed).table,work⟩ visits (solve g seed)) ∧
      Settled g (solve g seed) := by
  have old := solved (h.bounded ok) (seed := seed) (by rw [h.size]; exact normal)
  rw [← extension_eq ok h normal]
  apply resume (a := (solve f seed).table) ok old (old.size.trans h.size) old.normal bounded
    (fun _ _ a => a)
  intro i skipped cap j edge
  exact ⟨rfl, Classical.byContradiction fun missing => skipped (cover i j edge missing cap)⟩

/-- In particular, enqueue precisely the senders of new edges, in any
order. The statement imposes no scan of all ports to discover them. -/
theorem added_senders (ok : Bounded g) (h : Growth f g)
    (normal : ∀ i, i < g.size → Normal (seed i))
    (edits : ∀ i, i ∈ work ↔ ∃ j ∈ next g i, j ∉ next f i) :
    (∃ visits, Loop g ⟨(solve f seed).table,work⟩ visits (solve g seed)) ∧
      Settled g (solve g seed) := by
  apply resume_extension ok h normal
  · intro i hi
    obtain ⟨j,edge,_⟩ := (edits i).mp hi
    exact source_lt edge
  · exact fun i j edge missing _ => (edits i).mpr ⟨j,edge,missing⟩

end Yulang.UnifiedInference.SccProjection.Upper.Delta
