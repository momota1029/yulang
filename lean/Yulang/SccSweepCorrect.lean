import Yulang.SccSweepPass

/-! Correctness of the sweep for every bounded graph, list of inputs,
and dependency-first schedule of its strongly connected components.
The order within each component and the order of incomparable components
are arbitrary. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

variable {g : Graph} {s : State} {done : Nat → Prop} {a : Group} {r : Result}
    {ss : List Nat} {i j k b : Nat}

theorem Correct.shape (h : Correct g ss done s) (valid : Bounded g)
    (seeds : ∀ i ∈ ss, i < g.size) (all : ∀ i, i < g.size → done i) :
    Local.shape (s.trace g ss) = true := by
  simp only [Local.shape, State.trace, Bool.and_eq_true, beq_iff_eq,
    Array.all_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨h.out, h.roots⟩, ?_⟩, fun i hi => decide_eq_true (seeds i hi)⟩, ?_⟩, ?_⟩
  · intro i hi
    have bound := h.bounded _ (h.located i (all i (h.roots ▸ hi)))
    apply decide_eq_true
    simpa [State.root, Components.read, hi] using bound
  · intro i hi j mem
    apply decide_eq_true
    exact valid (i := i) (j := j) (by simpa [next, hi] using mem)
  · intro i hi j mem
    apply decide_eq_true
    exact h.bounded j (h.stored i j (by simpa [next, hi] using mem)).2.2

private theorem outside (h : Correct g ss done s) (miss : ¬ done i)
    (all : ∀ i, i < g.size → done i) : s.root i = i ∧ next s.out i = [] := by
  have hi := Nat.le_of_not_gt (mt (all i) miss)
  exact ⟨by simp [State.root, Components.read, Array.getElem?_eq_none (h.roots.symm ▸ hi : s.roots.size ≤ i)],
    by simp [next, Array.getElem?_eq_none (h.out.symm ▸ hi : s.out.size ≤ i)]⟩

/-- A folded table satisfies all local obligations. In particular a
removed input cannot become reachable via some different seed. -/
theorem Correct.collapse (h : Correct g ss done s) (valid : Bounded g)
    (seeds : ∀ i ∈ ss, i < g.size) (all : ∀ i, i < g.size → done i) :
    Local.Collapse (s.trace g ss) (fun i => s.live i = true) := by
  refine ⟨h.shape valid seeds all, ?_,
    fun i seed => (h.seed _ (all _ (seeds _ seed)) seed).1, ?_,
    fun i hi same => h.retained i (all i hi) same,
    fun i hi diff => h.alias i (all i hi) diff, fun i j edge => (h.stored i j edge).2.1⟩
  · intro x y same
    by_cases old : done x
    · exact (h.constant x old y same).1
    · have eq : x = y := by
        have alone : ∀ z, Path g x z → x = z := by
          intro z path
          induction path with
          | start => rfl
          | step _ edge ih => exact (old (all x (ih.symm ▸ source_lt edge))).elim
        exact alone y same.1
      exact congrArg s.root eq
  · intro x live
    change s.live x = true
    change s.root x ∈ ss.map s.root ∨ next s.out (s.root x) ≠ [] at live
    rcases live with inherited | branch
    · obtain ⟨y, seed, eq⟩ := List.mem_map.mp inherited
      have processed := all y (seeds y seed)
      obtain ⟨same, active⟩ := h.seed y processed seed
      have liveRoot := (h.constant y processed _ same).2.symm.trans active
      rw [eq] at liveRoot
      by_cases old : done x
      · cases state : s.live x with
        | true => rfl
        | false =>
          have inactive := (h.empty x old state).1
          exact ((h.constant x old _ inactive).2.symm.trans state).symm.trans liveRoot
      · rw [(outside h old all).1] at liveRoot
        exact liveRoot
    · by_cases old : done x
      · cases state : s.live x with
        | true => rfl
        | false => exact (branch (h.empty x old state).2).elim
      · obtain ⟨self, none⟩ := outside h old all
        exact (branch (by rw [self, none])).elim

variable {schedule : List Group}

/-- No post-check is necessary when the component schedule is known. -/
theorem certified (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size)
    (order : Schedule g (fun _ => False) schedule) :
    Local.check (reduce g ss schedule) = true := by
  obtain ⟨_, h, all⟩ := Correct.process valid order (start g ss)
  exact (h.collapse valid seeds all).check_ok

theorem accepts (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size)
    (order : Schedule g (fun _ => False) schedule) :
    (reduce g ss schedule).accepts = true :=
  Local.accepts (certified valid seeds order)

/-- Even if the number of components changes the order of evaluation,
the original list of inputs is observed exactly, including repetitions. -/
theorem independent (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size)
    (order : Schedule g (fun _ => False) schedule)
    {other : List Group} (another : Schedule g (fun _ => False) other)
    (i : Fin g.size) :
    (reduce g ss schedule).supports true i = (reduce g ss other).supports true i := by
  obtain ⟨_, base, answer⟩ := Trace.identical _ (accepts valid seeds order) i
  obtain ⟨_, reference, output⟩ := Trace.identical _ (accepts valid seeds another) i
  exact answer.trans (base.symm.trans (reference.trans output.symm))

end Yulang.UnifiedInference.SccProjection.Sweep
