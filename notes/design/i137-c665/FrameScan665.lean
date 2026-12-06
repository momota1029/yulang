import ErrorRun665

namespace Dots.I137.C665.ErrorRun

abbrev OffsetFragment := Nat × Range
abbrev Batch := List OffsetFragment

/-- One frame's already observed elements. A separator includes zero-width
Missing or any ordinary token/child; its subtree may emit elsewhere. -/
inductive Item where
  | error (bytes : Range)
  | separate
  deriving Repr, DecidableEq

def rawErrors (start : Nat) : List Item → List OffsetFragment
  | [] => []
  | .separate :: more => rawErrors (start+1) more
  | .error bytes :: more => (start,bytes) :: rawErrors (start+1) more

/-- The pending batch is in reverse arrival order so the tested previous end
is at its head. The index advances even for a separator. -/
def collect (start : Nat) (revPending : Batch) : List Item → List Batch
  | [] => if revPending.isEmpty then [] else [revPending.reverse]
  | .separate :: more =>
      if revPending.isEmpty then collect (start+1) [] more
      else revPending.reverse :: collect (start+1) [] more
  | .error next :: more =>
      match revPending with
      | [] => collect (start+1) [(start,next)] more
      | last::older =>
        if last.2.hi = next.lo then
          collect (start+1) ((start,next)::last::older) more
        else revPending.reverse :: collect (start+1) [(start,next)] more

/-- Exact partition of the raw Error-token observations, including indexes.
This is independent of the adjacency decision and forbids either borrowing
or dropping a fragment. -/
theorem collect_raw_exact (start : Nat) (revPending : Batch) (kids : List Item) :
    (collect start revPending kids).flatten =
      revPending.reverse ++ rawErrors start kids := by
  induction kids generalizing start revPending with
  | nil =>
    cases revPending <;> simp [collect,rawErrors]
  | cons k ks ih =>
    cases k with
    | separate =>
      cases revPending <;> simp [collect,rawErrors,ih]
    | error next =>
      cases revPending with
      | nil => simp [collect,rawErrors,ih]
      | cons last older =>
        by_cases h : last.2.hi = next.lo
        · simp [collect,rawErrors,h,ih,List.append_assoc]
        · simp [collect,rawErrors,h,ih,List.append_assoc]

/-- Preserve both the physical adjacency and raw-child-index adjacency of
the prefix of one already selected run. The first address is explicit. -/
inductive IndexedRun (first lo : Nat) : Nat → Nat → Batch → Prop
  | one (hi : Nat) (positive : lo < hi) :
      IndexedRun first lo first hi [(first,⟨lo,hi⟩)]
  | next {last mid hi : Nat} {xs : Batch}
      (run : IndexedRun first lo last mid xs) (positive : mid < hi) :
      IndexedRun first lo (last+1) hi (xs ++ [(last+1,⟨mid,hi⟩)])

theorem indexed_run_forgets_index {first lo last hi : Nat} {xs : Batch}
    (h : IndexedRun first lo last hi xs) :
    Run lo hi (xs.map Prod.snd) := by
  induction h with
  | one hi positive => exact .one hi positive
  | next _ positive ih =>
    simpa only [List.map_append,List.map_cons,List.map_nil] using Run.append ih positive

theorem indexed_run_first {first lo last hi : Nat} {xs : Batch}
    (h : IndexedRun first lo last hi xs) :
    ∃ p, xs.head? = some (first,p) ∧ p.lo = lo := by
  induction h with
  | one hi positive => exact ⟨⟨lo,hi⟩,rfl,rfl⟩
  | next _ _ ih =>
    obtain ⟨p,hp,hl⟩ := ih
    refine ⟨p,?_,hl⟩
    rw [List.head?_append, hp]
    rfl

theorem indexed_run_length {first lo last hi : Nat} {xs : Batch}
    (h : IndexedRun first lo last hi xs) :
    first + xs.length = last + 1 := by
  induction h with
  | one => rfl
  | next _ _ ih =>
    simp
    omega

/-- Full valid raw inputs only. Positive range checking in the Rust source
occurs before appending to the buffer. -/
def GoodInput : List Item → Prop
  | [] => True
  | .separate :: more => GoodInput more
  | .error r :: more => r.lo < r.hi ∧ GoodInput more

def PendingGood (next : Nat) (revPending : Batch) : Prop :=
  revPending = [] ∨
  ∃ first lo last hi, IndexedRun first lo last hi revPending.reverse ∧ last+1=next

def GoodBatches (bs : List Batch) : Prop :=
  ∀ xs ∈ bs, ∃ first lo last hi, IndexedRun first lo last hi xs

theorem singleton_pending (start : Nat) (r : Range) (hr : r.lo < r.hi) :
    PendingGood (start+1) [(start,r)] := by
  cases r with
  | mk lo hi =>
    exact Or.inr ⟨start,lo,start,hi,.one hi hr,rfl⟩

theorem indexed_run_right {first lo last hi : Nat} {xs : Batch}
    (h : IndexedRun first lo last hi xs) :
    ∃ r, xs.getLast? = some (last,r) ∧ r.hi = hi := by
  induction h with
  | one hi positive => exact ⟨⟨lo,hi⟩,rfl,rfl⟩
  | @next last mid hi xs run positive ih =>
    exact ⟨⟨mid,hi⟩, by simp, rfl⟩

theorem pending_end {start : Nat} {last : OffsetFragment} {rev : Batch}
    (h : PendingGood start (last::rev)) :
    ∃ first lo, IndexedRun first lo last.1 last.2.hi (last::rev).reverse ∧
      last.1+1=start := by
  rcases h with empty | ⟨first,lo,index,hi,r,hn⟩
  · contradiction
  · obtain ⟨e,he,eh⟩ := indexed_run_right r
    simp at he
    subst last
    subst hi
    exact ⟨first,lo,r,hn⟩

theorem extend_pending {start : Nat} {last : OffsetFragment} {rev : Batch}
    (pending : PendingGood start (last::rev)) (r : Range)
    (touching : last.2.hi = r.lo) (positive : r.lo < r.hi) :
    PendingGood (start+1) ((start,r)::last::rev) := by
  obtain ⟨first,lo,run,h⟩ := pending_end pending
  cases r with
  | mk rlo rhi =>
    change last.2.hi = rlo at touching
    subst rlo
    refine Or.inr ⟨first,lo,start,rhi,?_ ,rfl⟩
    have continued := IndexedRun.next run positive
    simpa only [List.reverse_cons, h] using continued

theorem pending_valid_batch {start : Nat} {last : OffsetFragment} {rev : Batch}
    (h : PendingGood start (last::rev)) :
    ∃ first lo index hi, IndexedRun first lo index hi (last::rev).reverse := by
  obtain ⟨first,lo,run,_⟩ := pending_end h
  exact ⟨first,lo,_,_,run⟩

theorem cons_good {b : Batch} {bs : List Batch}
    (h : ∃ first lo index hi, IndexedRun first lo index hi b)
    (rest : GoodBatches bs) : GoodBatches (b::bs) := by
  intro xs hx
  rcases List.mem_cons.mp hx with he | more
  · exact he ▸ h
  · exact rest xs more

/-- Every emitted batch is a genuine indexed run. Combined with
collect_raw_exact this separates the executable grouping policy from the
order and membership of the underlying raw observations. -/
theorem collect_good_batches (start : Nat) (rev : Batch) (kids : List Item)
    (p : PendingGood start rev) (ok : GoodInput kids) : GoodBatches (collect start rev kids) := by
  induction kids generalizing start rev with
  | nil =>
    cases rev with
    | nil => simp [collect,GoodBatches]
    | cons last more =>
      simpa only [collect, List.isEmpty_cons, Bool.false_eq_true, ite_false] using
        (cons_good (pending_valid_batch p) (by simp [GoodBatches] : GoodBatches []))
  | cons item kids ih =>
    cases item with
    | separate =>
      have tail : GoodInput kids := ok
      have empty : PendingGood (start+1) [] := Or.inl rfl
      cases rev with
      | nil => simpa [collect] using (ih _ _ empty tail)
      | cons last more =>
        simpa only [collect,List.isEmpty_cons, Bool.false_eq_true, ite_false] using
          cons_good (pending_valid_batch p) (ih _ _ empty tail)
    | error r =>
      have both : r.lo < r.hi ∧ GoodInput kids := ok
      have one := singleton_pending start r both.1
      cases rev with
      | nil => simpa only [collect] using ih _ _ one both.2
      | cons last more =>
        by_cases h : last.2.hi = r.lo
        · simpa only [collect,h,ite_true] using
            ih _ _ (extend_pending p r h both.1) both.2
        · simpa only [collect,h,ite_false] using
            cons_good (pending_valid_batch p) (ih _ _ one both.2)

theorem scan_batches_are_runs (start : Nat) (kids : List Item) (ok : GoodInput kids) :
    GoodBatches (collect start [] kids) :=
  collect_good_batches start [] kids (Or.inl rfl) ok

theorem contiguous_child_extends (start : Nat) (last : OffsetFragment) (older : Batch)
    (r : Range) (tail : List Item) (adjacent : last.2.hi = r.lo) :
    collect start (last::older) (.error r :: tail) =
      collect (start+1) ((start,r)::last::older) tail := by
  simp [collect,adjacent]

theorem separator_even_if_zero_width_flushes (start : Nat) (last : OffsetFragment)
    (older : Batch) (tail : List Item) :
    collect start (last::older) (.separate :: tail) =
      (last::older).reverse :: collect (start+1) [] tail := by
  simp [collect]

theorem gap_starts_a_new_run (start : Nat) (last : OffsetFragment) (older : Batch)
    (r : Range) (tail : List Item) (gap : last.2.hi ≠ r.lo) :
    collect start (last::older) (.error r :: tail) =
      (last::older).reverse :: collect (start+1) [(start,r)] tail := by
  simp [collect,gap]

#print axioms collect_raw_exact
#print axioms indexed_run_forgets_index
#print axioms indexed_run_first
#print axioms indexed_run_length
#print axioms singleton_pending
#print axioms indexed_run_right
#print axioms pending_end
#print axioms extend_pending
#print axioms pending_valid_batch
#print axioms cons_good
#print axioms collect_good_batches
#print axioms scan_batches_are_runs
#print axioms contiguous_child_extends
#print axioms separator_even_if_zero_width_flushes
#print axioms gap_starts_a_new_run

end Dots.I137.C665.ErrorRun
