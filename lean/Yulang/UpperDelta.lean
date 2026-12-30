import Yulang.UpperHistory

/-!
# Reusing a completed upper-bound sweep

The next sweep starts with the actual table, including any new demands.
A sender can be omitted if all its edges already satisfy its cap.
The ordinary pop still queues every changed destination. In particular,
a sender omitted initially can run later when another port tightens it.

The result compares the entire table with a full sweep from the *same*
entry table. It allows repeated work items, cycles and edge deletions.
Tracking edits at Rust call sites and the order of writes are outside
this result.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.Delta

open History (get Normal NormalState)
open Rust (Loop)

variable {f g : Graph} {seed : Nat → Cap} {a : Array Cap} {work order : List Nat}
  {s r old : State}

/-- Information carried between sweeps. It does not depend on the
initial stack or the order of the preceding run. -/
structure Settled (g : Graph) (s : State) : Prop where
  size : s.table.size = g.size
  normal : NormalState s
  done : s.work = []
  sent : ∀ i j, j ∈ next g i → ∀ t, Allows (s.read j) t → Allows (s.read i) t

private theorem settled (ok : Bounded g) (ready : Correct g seed s)
    (normal : NormalState s) (run : Loop g s order r) : Settled g r := by
  obtain ⟨done,valid,_⟩ := run.run.exact ok ready
  exact ⟨valid.size,History.finished normal run,done,
    fun i => valid.sent i (by simp [done])⟩

/-- The first full pass establishes the invariant from canonical seeds. -/
theorem full (ok : Bounded g) (normal : ∀ i, i < g.size → Normal (seed i))
    (run : Loop g (initial g seed) order r) : Settled g r := by
  have init : NormalState (initial g seed) := by
    intro i
    by_cases hi : i < g.size
    · rw [initial_read hi]; exact normal i hi
    simp [State.read,initial,hi,Normal]
  exact settled ok (start _ _) init run

/-- Every completed run from a valid stack over its own entry table
publishes exactly the full sweep's table when the masks are canonical. -/
theorem result (ok : Bounded g) (ready : Correct g s.read s)
    (normal : NormalState s) (warm : Loop g s order r) : r = solve g s.read := by
  obtain ⟨done,valid,_⟩ := warm.run.exact ok ready
  obtain ⟨p,e,run,_,_⟩ := linear ok (all_low g s.read)
  obtain ⟨_,cold,_,_⟩ := (Rust.loop_iff p e).mp run
  have closed := full ok (fun i _ => normal i) cold
  refine congr (congrArg State.mk ?_) (done.trans closed.done.symm)
  apply Array.ext (valid.size.trans closed.size.symm)
  intro i hi hi'
  have eq := History.same_cap (History.finished normal warm i) (closed.normal i)
    (fun t => (valid.exact done i t).trans (solve_iff ok s.read i t).symm)
  simpa only [State.read,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',
    Option.getD_some] using eq

/-- A certificate for replacing the full initial stack by any bounded
list. Only the initial stack changes, so the old termination argument
still pays for every subsequent push. -/
theorem sparse (ok : Bounded g) (size : a.size = g.size)
    (normal : ∀ i, Normal (get a i)) (bounded : ∀ i ∈ work, i < g.size)
    (sent : ∀ i ∉ work, ∀ j ∈ next g i, ∀ t, Allows (get a j) t → Allows (get a i) t) :
    (∃ visits, Loop g ⟨a,work⟩ visits (solve g (get a))) ∧ Settled g (solve g (get a)) := by
  have ready : Correct g (get a) ⟨a,work⟩ := by
    refine ⟨size,bounded,?_,fun _ _ _ h => h,sent⟩
    intro i t h
    by_cases hi : i < g.size
    · exact h i hi .start
    simp [State.read,size,hi,Allows]
  have cheap : Cheap 11 ⟨a,work⟩ := fun _ _ _ => score_limit _
  obtain ⟨p,e,run⟩ := terminates ok ready cheap _ (Nat.le_refl _)
  obtain ⟨visits,warm,_,_⟩ := (Rust.loop_iff p e).mp run
  have eq : _ = solve g (get a) := result (s := ⟨a,work⟩) ok ready normal warm
  rw [← eq]
  exact ⟨⟨visits,warm⟩,settled ok ready normal warm⟩

/-- After a completed sweep, enqueue senders whose cap changed or
which gained a supplier. Senders without a cap or without suppliers
can always be omitted. A destination can only have tightened, so it
still satisfies every unchanged sender on a retained edge. -/
theorem resume (ok : Bounded g) (prior : Settled f old)
    (size : a.size = g.size) (normal : ∀ i, Normal (get a i))
    (bounded : ∀ i ∈ work, i < g.size)
    (tighter : ∀ j t, Allows (get a j) t → Allows (old.read j) t)
    (kept : ∀ i ∉ work, get a i ≠ none → ∀ j ∈ next g i,
      get a i = old.read i ∧ j ∈ next f i) :
    (∃ visits, Loop g ⟨a,work⟩ visits (solve g (get a))) ∧ Settled g (solve g (get a)) := by
  apply sparse ok size normal bounded
  intro i skipped j edge t allow
  by_cases absent : get a i = none
  · rw [absent]; trivial
  obtain ⟨same,oldEdge⟩ := kept i skipped absent j edge
  rw [same]
  exact prior.sent i j oldEdge t (tighter j t allow)

/-- When only edges were removed there is no need to scan even the
entry table. Its current contents are already the full result. -/
theorem unchanged (ok : Bounded g) (prior : Settled f old)
    (size : f.size = g.size) (subset : ∀ i j, j ∈ next g i → j ∈ next f i) :
    solve g old.read = old := by
  obtain ⟨⟨_,fast⟩,_⟩ := resume (work := []) (a := old.table) ok prior
    (prior.size.trans size) prior.normal (by simp)
    (fun _ _ h => h) (fun i _ _ j e => ⟨rfl,subset i j e⟩)
  exact (fast.unique .done).2.trans (congrArg (State.mk _) prior.done.symm)

end Yulang.UnifiedInference.SccProjection.Upper.Delta
