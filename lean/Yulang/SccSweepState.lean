import Yulang.SccSweep

/-! Invariants at a component boundary. A processed vertex can depend
only on other processed vertices. Its final root and all reachable
seed identities therefore survive later writes to the table. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

variable {g : Graph} {s : State} {done : Nat → Prop} {a : Group} {r : Result}
    {ss : List Nat} {i j k b : Nat}

abbrev Leaves (g : Graph) (s : State) (i b : Nat) :=
  Local.Exit (s.trace g []) (fun j => s.live j = true) i b

structure Correct (g : Graph) (ss : List Nat) (done : Nat → Prop) (s : State) : Prop where
  roots : s.roots.size = g.size
  active : s.active.size = g.size
  out : s.out.size = g.size
  bounded : ∀ i, done i → i < g.size
  closed : ∀ i, done i → ∀ j ∈ next g i, done j
  present : ∀ i, s.live i = true → done i
  located : ∀ i, done i → done (s.root i)
  constant : ∀ i, done i → ∀ j, Mutual g i j → s.root i = s.root j ∧ s.live i = s.live j
  seed : ∀ i, done i → i ∈ ss → Mutual g i (s.root i) ∧ s.live i = true
  empty : ∀ i, done i → s.live i = false → Mutual g i (s.root i) ∧ next s.out (s.root i) = []
  retained : ∀ i, done i → Mutual g i (s.root i) →
    ∀ b, b ∈ next s.out (s.root i) ↔ Leaves g s i b
  alias : ∀ i, done i → ¬ Mutual g i (s.root i) → ∀ b, Leaves g s i b ↔ s.root i = b
  stored : ∀ i j, j ∈ next s.out i → done i ∧ s.root i = i ∧ done j

theorem start (g : Graph) (ss : List Nat) :
    Correct g ss (fun _ => False) (initial g.size) := by
  constructor <;> try simp [initial]
  · intro i
    by_cases hi : i < g.size <;> simp [State.live, hi]
  · intro i j
    by_cases hi : i < g.size <;> simp [next, hi]

namespace Correct

theorem along (h : Correct g ss done s) (old : done i) (p : Path g i j) : done j := by
  induction p with
  | start => exact old
  | step _ edge ih => exact h.closed _ ih _ edge

theorem fresh (h : Correct g ss done s) (ok : Next g done a)
    (mem : i ∈ a.members) : ¬ done i :=
  fun old => ok.fresh (h.along old ((ok.exact i).mp mem).2)

theorem hit (h : Correct g ss done s) (valid : Bounded g) (ok : Next g done a)
    (r : Result) (mem : i ∈ a.members) :
    (s.install a r).root i = r.root ∧ (s.install a r).live i = r.live := by
  have lt := ((ok.exact i).mp mem).1.lt valid ok.bound
  unfold State.root Components.read State.live State.install
  dsimp
  rw [(mark_spec ..).2, (mark_spec ..).2, h.roots, h.active]
  simp [mem, lt]

theorem unchanged (h : Correct g ss done s) (ok : Next g done a) (r : Result) (old : done i) :
    (s.install a r).root i = s.root i ∧ (s.install a r).live i = s.live i ∧
      next (s.install a r).out i = next s.out i := by
  have outside : i ∉ a.members := fun mem => h.fresh ok mem old
  have ne : a.leader ≠ i := by rintro rfl; exact ok.fresh old
  unfold State.root Components.read State.live State.install next
  dsimp
  rw [(mark_spec ..).2, (mark_spec ..).2, Array.getElem?_setIfInBounds]
  simp [outside, ne]

theorem written (h : Correct g ss done s) (ok : Next g done a) (r : Result) :
    next (s.install a r).out a.leader = r.edges := by
  simp [State.install, next, h.out, ok.bound]

theorem keep_leaves (h : Correct g ss done s) (ok : Next g done a) (r : Result) (old : done i) :
    Leaves g (s.install a r) i b ↔ Leaves g s i b := by
  unfold Leaves Local.Exit
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro same
  apply and_congr_right
  intro edge
  obtain ⟨root, live, _⟩ := h.unchanged ok r (h.closed x (h.along old same.1) y edge)
  change (_ ∧ (s.install a r).live y = true ∧ (s.install a r).root y = b) ↔
    (_ ∧ s.live y = true ∧ s.root y = b)
  rw [root, live]
  rfl

theorem new_leaves (h : Correct g ss done s) (ok : Next g done a)
    (r : Result) (mem : i ∈ a.members) :
    Leaves g (s.install a r) i b ↔ b ∈ exits g s a := by
  rw [mem_exits]
  have first := (ok.exact i).mp mem
  constructor
  · rintro ⟨x, y, same, edge, external, active, root⟩
    have inside := (ok.exact x).mpr (first.trans same)
    have outside : y ∉ a.members := fun m => external (first.symm.trans ((ok.exact y).mp m))
    obtain ⟨eq, live, _⟩ := h.unchanged ok r (ok.dependencies x inside y edge outside)
    exact ⟨x, inside, y, edge, live.symm.trans active, eq.symm.trans root⟩
  · rintro ⟨x, inside, y, edge, active, root⟩
    have present := h.present y active
    obtain ⟨eq, live, _⟩ := h.unchanged ok r present
    exact ⟨x, y, first.symm.trans ((ok.exact x).mp inside), edge,
      fun m => h.fresh ok ((ok.exact y).mpr (first.trans m)) present,
      live.trans active, eq.trans root⟩

theorem destination (h : Correct g ss done s) (mem : b ∈ exits g s a) : done b := by
  obtain ⟨_, _, y, _, active, rfl⟩ := mem_exits.mp mem
  exact h.located _ (h.present y active)

end Correct

end Yulang.UnifiedInference.SccProjection.Sweep
