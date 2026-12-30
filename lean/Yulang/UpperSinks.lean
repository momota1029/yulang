import Yulang.RustUpper

/-!
# Omitting initial upper-bound work at sinks

A pop at an empty adjacency leaves the table and the remaining stack
untouched. Keep all pushes, even when their destination is itself a sink.
The simulation compares raw tables and needs no canonicality hypothesis.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.Rust

/-- Delete only sink occurrences from a stack in pop order. The third
list records the omitted entries in order, including duplicates. -/
inductive DropSinks (g : Graph) : List Nat → List Nat → List Nat → Prop where
  | nil : DropSinks g [] [] []
  | keep {i xs ys ds} : DropSinks g xs ys ds → DropSinks g (i :: xs) (i :: ys) ds
  | skip {i xs ys ds} : next g i = [] → DropSinks g xs ys ds →
      DropSinks g (i :: xs) ys (i :: ds)

variable {g : Graph} {xs ys ds : List Nat} {s r : State} {order : List Nat}

theorem DropSinks.cost (h : DropSinks g xs ys ds) :
    xs.length = ys.length + ds.length ∧ reads g xs = reads g ys := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | keep _ ih =>
    simp only [reads, List.map_cons, List.sum_cons, List.length_cons] at *
    exact ⟨by omega, by rw [ih.2]⟩
  | skip sink _ ih =>
    simp only [reads, List.map_cons, List.sum_cons, List.length_cons, sink,
      List.length_nil, Nat.zero_add] at *
    exact ⟨by omega, ih.2⟩

-- The same write appends the same index at the top of both stacks,
-- independently of which occurrences were left off the initial stack.
private theorem scan_drop {s t : State} (u : Cap) (js : List Nat)
    (eq : s.table = t.table) (h : DropSinks g s.work t.work ds) :
    (scan u s js).table = (scan u t js).table ∧
    DropSinks g (scan u s js).work (scan u t js).work ds := by
  induction js generalizing s t with
  | nil => exact ⟨eq,h⟩
  | cons j js ih =>
    cases s with | mk a xs =>
    cases t with | mk b ys =>
    change a = b at eq
    subst b
    apply ih (s := send u ⟨a,xs⟩ j) (t := send u ⟨a,ys⟩ j) <;>
      by_cases same : meet (a[j]?.getD none) u = a[j]?.getD none <;>
      simp only [send, State.read, same, ↓reduceIte]
    · exact h
    · exact .keep h

/-- The original and shortened executions return exactly the same state.
The only omitted pops are the deletions specified by the initial stack. -/
theorem Loop.omitSinks (run : Loop g s order r) (h : DropSinks g s.work ys ds) :
    ∃ order', Loop g ⟨s.table,ys⟩ order' r ∧ DropSinks g order order' ds := by
  induction run generalizing ys ds with
  | done =>
    cases h
    exact ⟨[], .done, .nil⟩
  | @step a i xs order r rest ih =>
    cases h with
    | skip sink tail =>
      simp only [pop_eq, pop, scan, sink, List.foldl_nil] at ih
      obtain ⟨order',run,drop⟩ := ih tail
      exact ⟨order', run, .skip sink drop⟩
    | @keep _ _ zs _ tail =>
      have same := scan_drop (s := ⟨a,xs⟩) (t := ⟨a,zs⟩)
        (a[i]?.getD none) (next g i) rfl tail
      obtain ⟨order',run,drop⟩ := ih same.2
      change Loop g ⟨(pop g a i xs).table, (pop g a i zs).work⟩ order' r at run
      rw [show (pop g a i xs).table = (pop g a i zs).table from same.1] at run
      exact ⟨i :: order', .step run, .keep drop⟩

theorem DropSinks.filter (g : Graph) (xs : List Nat) :
    DropSinks g xs (xs.filter fun i => !(next g i).isEmpty)
      (xs.filter fun i => (next g i).isEmpty) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    cases e : next g i with
    | nil => simpa [e] using DropSinks.skip e ih
    | cons j js => simpa [e] using DropSinks.keep (i := i) ih

/-- The Rust seed scan visits ascending indices and pops from the end. -/
def withoutSinks (g : Graph) (seed : Nat → Cap) : State :=
  ⟨(initial g seed).table,
    ((List.range g.size).filter fun i => (seed i).isSome && !(next g i).isEmpty).reverse⟩

theorem withoutSinks_iff (ok : Bounded g) (seed : Nat → Cap) :
    (∃ order, Loop g (withoutSinks g seed) order r) ↔ r = solve g seed := by
  obtain ⟨p,e,h,_,_⟩ := linear ok (all_low g seed)
  obtain ⟨_,run,_,_⟩ := (loop_iff p e).mp h
  obtain ⟨order,short,_⟩ := run.omitSinks (DropSinks.filter g (initial g seed).work)
  have eq : Loop g (withoutSinks g seed) order (solve g seed) := by
    simpa only [withoutSinks, initial, List.filter_reverse, List.filter_filter, Bool.and_comm]
      using short
  exact ⟨fun ⟨_,other⟩ => (other.unique eq).2, fun same => same.symm ▸ ⟨order,eq⟩⟩

end Yulang.UnifiedInference.SccProjection.Upper.Rust
