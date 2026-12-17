import Yulang.SccKosaraju
import Yulang.SccSweepWork
import Yulang.SccKernelReach

/-!
# When may a captured binding be specialized?

A function can be callable before its declaration, yet mention a computed
binding. Its nominal inputs (including the dictionary chosen through a
stored alias) are not available until the binding has been checked.

`Ready` quantifies over all dependencies, including mutual recursion.
`solve` computes the first eligible cut by a single max sweep on the
dependency-first SCCs. The inputs are the resolved reference graph and
the latest directly required initializer per function, zero if none.
A cut only permits another ordinary inference attempt. It does not grant
a type or commit an unresolved method.
-/
namespace Yulang.UnifiedInference.SccProjection.CaptureFrontier

open Sweep (Next Group Schedule mark mark_spec extend)

def Ready (g : Graph) (need : Nat → Nat) (i cut : Nat) :=
  ∀ j, Path g i j → need j ≤ cut

def get (t : Array Nat) (i : Nat) := t[i]?.getD 0

def maximum (f : Nat → Nat) (xs : List Nat) :=
  xs.foldl (fun acc i => max acc (f i)) 0

def bound (g : Graph) (need : Nat → Nat) (t : Array Nat) (a : Group) :=
  maximum (fun i => max (need i) (maximum (get t) (next g i))) a.members

def step (g : Graph) (need : Nat → Nat) (t : Array Nat) (a : Group) :=
  mark t a.members (bound g need t a)

def sweep (g : Graph) (need : Nat → Nat) (as : List Group) :=
  as.foldl (step g need) (Array.replicate g.size 0)

def solve (g : Graph) (need : Nat → Nat) :=
  sweep g need (Kosaraju.partition g)

variable {g : Graph} {need : Nat → Nat} {t : Array Nat} {a : Group} {done : Nat → Prop}
    {i j k cut : Nat} {as : List Group}

private theorem maximum_le (f : Nat → Nat) (xs : List Nat) :
    maximum f xs ≤ cut ↔ ∀ k ∈ xs, f k ≤ cut := by
  suffices ∀ n, xs.foldl (fun acc i => max acc (f i)) n ≤ cut ↔
      n ≤ cut ∧ ∀ k ∈ xs, f k ≤ cut by
    simpa [maximum] using this 0
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.max_le, and_assoc]

private theorem bound_le :
    bound g need t a ≤ cut ↔
      ∀ k ∈ a.members, need k ≤ cut ∧ ∀ j ∈ next g k, get t j ≤ cut := by
  simp only [bound, maximum_le, Nat.max_le]

private structure Correct (g : Graph) (need : Nat → Nat) (done : Nat → Prop)
    (t : Array Nat) : Prop where
  size : t.size = g.size
  closed : ∀ i, done i → ∀ j, Path g i j → done j
  earlier : ∀ i, done i → ∀ n, get t i ≤ n ↔ Ready g need i n
  later : ∀ i, ¬done i → get t i = 0

private theorem Correct.fresh (h : Correct g need done t) (ok : Next g done a)
    (here : i ∈ a.members) : ¬done i :=
  fun prev => ok.fresh (h.closed _ prev _ ((ok.exact i).mp here).2)

private theorem Correct.group (h : Correct g need done t) (ok : Next g done a)
    (here : i ∈ a.members) : bound g need t a ≤ cut ↔ Ready g need i cut := by
  rw [bound_le]
  constructor
  · intro below j path
    have walk : j ∈ a.members ∨ Ready g need j cut := by
      induction path with
      | start => exact .inl here
      | @step u v _ edge ih =>
        by_cases later : v ∈ a.members
        · exact .inl later
        right
        rcases ih with inside | ready
        · exact (h.earlier _ (ok.dependencies u inside v edge later) _).mp
            ((below u inside).2 v edge)
        · exact fun k p => ready k ((Path.step .start edge).trans p)
    exact walk.elim (fun mem => (below j mem).1) (fun ready => ready _ .start)
  · intro ready k mem
    have p := ((ok.exact i).mp here).2.trans ((ok.exact k).mp mem).1
    refine ⟨ready k p, fun j edge => ?_⟩
    by_cases inner : j ∈ a.members
    · rw [h.later _ (h.fresh ok inner)]
      exact Nat.zero_le _
    · exact (h.earlier _ (ok.dependencies k mem j edge inner) _).mpr
        fun u q => ready _ ((p.step edge).trans q)

private theorem Correct.advance (h : Correct g need done t) (ok : Next g done a)
    (valid : Bounded g) : Correct g need (extend done a) (step g need t a) := by
  refine ⟨(mark_spec ..).1.trans h.size, ?_, ?_, ?_⟩
  · intro i prev j path
    induction path with
    | start => exact prev
    | @step u v _ edge ih =>
      rcases ih with earlier | here
      · exact .inl (h.closed _ earlier _ (.step .start edge))
      · by_cases inside : v ∈ a.members
        · exact .inr inside
        · exact .inl (ok.dependencies _ here _ edge inside)
  · intro i prev n
    by_cases here : i ∈ a.members
    · have lt : i < t.size := h.size.symm ▸ ((ok.exact i).mp here).1.lt valid ok.bound
      simpa [get, step, (mark_spec ..).2, here, lt] using h.group (cut := n) ok here
    · have before : done i := prev.resolve_right here
      simpa [get, step, (mark_spec ..).2, here] using h.earlier _ before n
  · intro i later
    have outside : i ∉ a.members := fun here => later (.inr here)
    simpa [get, step, (mark_spec ..).2, outside] using h.later i (fun prev => later (.inl prev))

theorem sweep_iff (valid : Bounded g) (order : Schedule g (fun _ => False) as)
    (inside : i < g.size) :
    get (sweep g need as) i ≤ cut ↔ Ready g need i cut := by
  have run : ∀ {xs p}, Schedule g p xs → ∀ t, Correct g need p t →
      (get (xs.foldl (step g need) t) i ≤ cut ↔ Ready g need i cut) := by
    intro xs p sched
    induction sched with
    | complete all => exact fun _ h => h.earlier _ (all _ inside) _
    | more ok _ ih => exact fun _ h => ih _ (h.advance ok valid)
  exact run order _ ⟨by simp, by simp, by simp, by intro i _; simp [get,Array.getElem?_replicate]; split <;> rfl⟩

theorem solve_iff (valid : Bounded g) (inside : i < g.size) :
    get (solve g need) i ≤ cut ↔ Ready g need i cut :=
  sweep_iff valid (Kosaraju.schedule valid) inside

/-- Two vertex visits (reduce and publish) and one read of each
dependency after the two DFSs. Includes repeated references. -/
def work (g : Graph) (as : List Group) :=
  let members := as.flatMap Group.members
  2 * members.length + (members.flatMap (next g)).length

theorem linear (valid : Bounded g) :
    work g (Kosaraju.partition g) = 2 * g.size + Local.arcCount g := by
  have order := Kosaraju.schedule valid
  simp [work, (Sweep.perm valid order).length_eq, Sweep.scan_once valid order]

/-- A specialization which reads only reachable initialized slots gives
the same result at its first cut as after all initializers. This statement
also applies to computations returning an error. -/
theorem at_first {α β : Type} (valid : Bounded g) (inside : i < g.size)
    (specialize : (Nat → α) → β)
    (uses : ∀ a b, (∀ j, Path g i j → a j = b j) → specialize a = specialize b)
    (values : Nat → Nat → α)
    (immutable : ∀ j a b, need j ≤ a → a ≤ b → values a j = values b j)
    (later : get (solve g need) i ≤ cut) :
    specialize (values (get (solve g need) i)) = specialize (values cut) := by
  apply uses
  intro j path
  exact immutable j _ _ ((solve_iff valid inside).mp (Nat.le_refl _) j path) later

/-- Independent replay uses bit closure per source. It never reads
the SCC partition or an intermediate cut. -/
def replay (g : Graph) (need : Nat → Nat) (i : Nat) :=
  let reachable := Kernel.close g.size (Components.edges g) [i]
  maximum need ((List.range g.size).filter reachable.testBit)

theorem replay_eq (valid : Bounded g) (inside : i < g.size) :
    replay g need i = get (solve g need) i := by
  have test (j : Nat) : (Kernel.close g.size (Components.edges g) [i]).testBit j ↔
      Path g i j := by
    simpa using Kernel.close_iff valid (es := Components.edges g)
      (fun _ _ => Components.mem_edges) [i] j
  have eq (n : Nat) : replay g need i ≤ n ↔ get (solve g need) i ≤ n := by
    rw [solve_iff valid inside]
    simp only [replay, maximum_le, List.mem_filter, List.mem_range, test]
    exact ⟨fun h j p => h j ⟨p.lt valid inside,p⟩, fun h j c => h j c.2⟩
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

def check (g : Graph) (need : Array Nat) (result : List Nat) : Bool :=
  decide (need.size = g.size) &&
  g.toList.all (fun xs => xs.all fun k => decide (k < g.size)) &&
  decide (result = (List.range g.size).map (replay g (get need)))

theorem check_iff {needs : Array Nat} {result : List Nat} :
    check g needs result ↔ needs.size = g.size ∧ Bounded g ∧
      result = (List.range g.size).map (get (solve g (get needs))) := by
  have eq (ok : Bounded g) : (List.range g.size).map (replay g (get needs)) =
      (List.range g.size).map (get (solve g (get needs))) :=
    List.map_congr_left fun _ h => replay_eq ok (List.mem_range.mp h)
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, Array.all_toList,
    Array.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨size, edges⟩, res⟩
    have ok : Bounded g := by
      intro a b e
      have ha := source_lt e
      apply edges a ha b
      simpa [next, ha] using e
    exact ⟨size,ok,res.trans (eq ok)⟩
  · rintro ⟨size,ok,res⟩
    refine ⟨⟨size,?_⟩,res.trans (eq ok).symm⟩
    intro a ha b e
    exact ok (show b ∈ next g a by simpa [next, ha] using e)

end Yulang.UnifiedInference.SccProjection.CaptureFrontier
