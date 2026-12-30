import Fresh.ScriptMultiplicity

/-!
# Second pulses in the multiplicity graph (§§5.2–5.4)

One graph fixes the emissions, open rows and visible incoming edges for
one group of triggering operations. An edge representing the same action
twice is already excluded. Every ordinary input contributes once per
pulse, including parallel occurrences. Choice takes the maximum, including
the seed. This last convention agrees with adding the seed outside the
maximum when a choice has zero seed.

Increasing the set of repeated rows cannot create a new first pulse.
Propagate only second pulses, through rows with old count one. The proof
uses the executable finite worklist from Fresh.UnionReach and permits
cycles. The scope is the static count abstraction. Extraction from source
and the actual number of runtime resumptions remain outside this model.
-/
namespace Yulang.VisitDeltas

open Fresh.ScriptSuffix.Multiplicity (Graph Gate Counts merge total)
open Fresh.Interval.UnionFlow (reach path)

/-- Fixed repetitions and new handler gates both require saturation at
two whenever the row is positive. Marks can include rows with no seed. -/
def demand (g : Gate) (c : Counts) : Nat :=
  let n := merge g.choice g.seed (total g.choice c g.inputs)
  min 2 (if g.repeated then 2 * n else n)

structure Closed (p : Graph) (marks : List Nat) (c : Counts) : Prop where
  rows : ∀ g ∈ p, demand g c ≤ c g.row
  marked : ∀ i ∈ marks, 0 < c i → 2 ≤ c i

structure Least (p : Graph) (marks : List Nat) (c : Counts) : Prop extends Closed p marks c where
  least : ∀ d, Closed p marks d → ∀ i, c i ≤ d i

variable {p : Graph} {marks : List Nat} {c d : Counts}

private theorem total_ge (choice : Bool) (c : Counts) {i : Nat} {xs : List Nat}
    (member : i ∈ xs) : c i ≤ total choice c xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [total, merge]
    rcases List.mem_cons.mp member with rfl | mem
    · split <;> omega
    · have := ih mem
      split <;> omega

private theorem transfer (closed : Closed p marks c) {g : Gate} (mem : g ∈ p)
    {i : Nat} (edge : i ∈ g.inputs) : min 2 (c i) ≤ c g.row := by
  have h := closed.rows g mem
  have le := total_ge g.choice c edge
  simp only [demand, merge] at h
  split at h <;> split at h <;> omega

theorem bounded (solved : Least p marks c) (i : Nat) : c i ≤ 2 := by
  refine solved.least (fun _ => 2) ⟨?_, ?_⟩ i
  · exact fun g _ => Nat.min_le_left _ _
  · exact fun _ _ _ => Nat.le_refl _

/-! A cold solver can supply a finite witness to leastness. A step
may jump directly from zero to two at a marked row when it receives
its first contribution. Steps need only be locally justified in the
state immediately before the increase. -/
inductive Cold (p : Graph) (marks : List Nat) : Counts → Prop where
  | zero : Cold p marks (fun _ => 0)
  | increase {c : Counts} (before : Cold p marks c) (g : Gate) (member : g ∈ p)
      (n : Nat) (higher : c g.row < n)
      (allowed : n ≤ demand g c ∨ g.row ∈ marks ∧ 0 < demand g c ∧ n ≤ 2) :
      Cold p marks (Fresh.ScriptSuffix.Multiplicity.set c g.row n)

private theorem monotone (g : Gate) (le : ∀ i, c i ≤ d i) : demand g c ≤ demand g d := by
  have bound (xs : List Nat) : total g.choice c xs ≤ total g.choice d xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      simp only [total, merge]
      have := le i
      split <;> omega
  have := bound g.inputs
  simp only [demand, merge]
  split <;> split <;> omega

theorem Cold.least (trace : Cold p marks c) (done : Closed p marks c) : Least p marks c := by
  refine ⟨done, ?_⟩
  clear done
  intro d closed
  induction trace with
  | zero => exact fun _ => Nat.zero_le _
  | increase prev g member n higher allowed ih =>
    intro i
    unfold Fresh.ScriptSuffix.Multiplicity.set
    split
    · rename_i same
      subst i
      have room := Nat.le_trans (monotone g ih) (closed.rows g member)
      rcases allowed with ok | ⟨gate, pos, cap⟩
      · exact Nat.le_trans ok room
      · exact Nat.le_trans cap (closed.marked _ gate (Nat.lt_of_lt_of_le pos room))
    · exact ih _

/-- Filter the adjacency to the rows still capable of accepting a
second pulse. The implementation may perform this test on demand. -/
def edges (p : Graph) (c : Counts) : Fresh.Components.Graph :=
  p.flatMap fun g =>
    if c g.row = 1 then g.inputs.map (fun i => (i, g.row)) else []

def pulses (p : Graph) (c : Counts) (extra : List Nat) : List Nat :=
  reach (edges p c) (extra.filter fun i => c i == 1)

def update (p : Graph) (c : Counts) (extra : List Nat) : Counts :=
  let reached := pulses p c extra
  fun i => if i ∈ reached then 2 else c i

variable {extra : List Nat} {i j : Nat}

private theorem edge_iff : (i, j) ∈ edges p c ↔
    c j = 1 ∧ ∃ g ∈ p, i ∈ g.inputs ∧ g.row = j := by
  simp only [edges, List.mem_flatMap]
  constructor
  · rintro ⟨g, mem, e⟩
    split at e
    · rename_i one
      obtain ⟨x, hx, h⟩ := List.mem_map.mp e
      cases h
      exact ⟨one, g, mem, hx, rfl⟩
    · contradiction
  · rintro ⟨one, g, mem, e, rfl⟩
    exact ⟨g, mem, by rw [ite_eq_left one]; exact List.mem_map.mpr ⟨i, e, rfl⟩⟩

private theorem start (marked : i ∈ extra) (one : c i = 1) : i ∈ pulses p c extra :=
  (path ..).mpr ⟨i, List.mem_filter.mpr ⟨marked, by simp [one]⟩, .refl⟩

theorem pulse_one (hit : i ∈ pulses p c extra) : c i = 1 := by
  obtain ⟨x, hx, route⟩ := (path ..).mp hit
  cases route with
  | refl => exact eq_of_beq (List.mem_filter.mp hx).2
  | next _ e => exact (edge_iff.mp e).1

theorem pending_iff :
    update p c extra i = 1 ↔ c i = 1 ∧ i ∉ pulses p c extra := by
  by_cases hit : i ∈ pulses p c extra <;> simp [update, hit]

theorem many_iff :
    2 ≤ update p c extra i ↔ 2 ≤ c i ∨ i ∈ pulses p c extra := by
  by_cases hit : i ∈ pulses p c extra <;> simp [update, hit]

theorem zero_iff : update p c extra i = 0 ↔ c i = 0 := by
  by_cases hit : i ∈ pulses p c extra
  · simp [update, hit, pulse_one hit]
  · simp [update, hit]

private theorem propagated (old : Closed p marks c) {g : Gate} (mem : g ∈ p)
    (edge : i ∈ g.inputs) (hit : i ∈ pulses p c extra) (small : c g.row < 2) :
    g.row ∈ pulses p c extra := by
  have le := transfer old mem edge
  rw [pulse_one hit] at le
  obtain ⟨x, hx, route⟩ := (path ..).mp hit
  exact (path ..).mpr ⟨x, hx, .next route (edge_iff.mpr ⟨by omega, g, mem, edge, rfl⟩)⟩

private theorem same_total (choice : Bool) (xs : List Nat) (eq : ∀ i ∈ xs, c i = d i) :
    total choice c xs = total choice d xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total, total, eq i (.head _), ih (fun x hx => eq x (.tail _ hx))]

theorem updated_closed (old : Closed p marks c) (extra : List Nat) :
    Closed p (marks ++ extra) (update p c extra) := by
  constructor
  · intro g mem
    by_cases large : 2 ≤ update p c extra g.row
    · exact Nat.le_trans (Nat.min_le_left ..) large
    have miss : g.row ∉ pulses p c extra := by
      intro hit
      simp [update, hit] at large
    have row : update p c extra g.row = c g.row := by simp [update, miss]
    rw [row] at large ⊢
    have eq := same_total (c := update p c extra) (d := c) g.choice g.inputs (by
      intro i e
      have m : i ∉ pulses p c extra := fun h => miss (propagated old mem e h (by omega))
      simp [update, m])
    unfold demand
    rw [eq]
    exact old.rows g mem
  · intro i marked pos
    unfold update at pos ⊢
    split
    · exact Nat.le_refl _
    · rename_i miss
      rw [ite_eq_right miss] at pos
      rcases List.mem_append.mp marked with prior | added
      · exact old.marked _ prior pos
      · have ne : c i ≠ 1 := fun h => miss (start added h)
        omega

private theorem required (solved : Least p marks c) (closed : Closed p (marks ++ extra) d)
    (hit : i ∈ pulses p c extra) : 2 ≤ d i := by
  have before : Closed p marks d :=
    ⟨closed.rows, fun j m => closed.marked j (List.mem_append_left _ m)⟩
  obtain ⟨x, hx, route⟩ := (path ..).mp hit
  have first : 2 ≤ d x := by
    obtain ⟨mark, once⟩ := List.mem_filter.mp hx
    have one : c x = 1 := eq_of_beq once
    have le := solved.least _ before x
    exact closed.marked _ (List.mem_append_right _ mark) (by omega)
  clear hit
  induction route with
  | refl => exact first
  | next _ edge ih =>
    obtain ⟨_, g, mem, e, rfl⟩ := edge_iff.mp edge
    have le := transfer closed mem e
    omega

/-- Any finite batch of newly repeated gates yields the least solution
on the same inputs. Neither acyclicity nor disjoint sources are required. -/
theorem update_least (solved : Least p marks c) (extra : List Nat) :
    Least p (marks ++ extra) (update p c extra) := by
  refine ⟨updated_closed solved.toClosed extra, ?_⟩
  intro d closed i
  unfold update
  split
  · exact required solved closed ‹_›
  · exact solved.least _ ⟨closed.rows, fun j m => closed.marked j (List.mem_append_left _ m)⟩ _

theorem cold_exact (old : Least p marks c) (cold : Least p (marks ++ extra) d) :
    update p c extra = d := by
  have next := update_least old extra
  exact funext fun i => Nat.le_antisymm (next.least d cold.toClosed i)
    (cold.least _ next.toClosed i)

/-!
A visit in one group can mark a gate shared with another group. A batch
can contain the enabled gates from one group or from a simultaneous round.
The counts below describe the mathematical state of each group. The
pending set characterization above lets one keep only rows with count one
after processing the initial triggers.
-/

structure System (Key : Type) where
  rows : Key → Graph
  visit : Key → Nat → Nat → Prop

structure State (Key : Type) where
  marks : List Nat
  counts : Key → Counts

variable {Key : Type} (sys : System Key)

def Trigger (s : State Key) (gate : Nat) : Prop :=
  ∃ k action, sys.visit k action gate ∧ 2 ≤ s.counts k action

def Stable (s : State Key) : Prop :=
  ∀ gate, Trigger sys s gate → gate ∈ s.marks

def advance (s : State Key) (batch : List Nat) : State Key :=
  ⟨s.marks ++ batch, fun k => update (sys.rows k) (s.counts k) batch⟩

/-- Once all old triggers have been processed, an unmarked gate is
enabled exactly when some newly promoted row triggers it. There is no
need to rescan actions already at two. -/
theorem trigger_iff (s : State Key) (batch : List Nat)
    (processed : ∀ i, Trigger sys s i → i ∈ s.marks ++ batch)
    (gate : Nat) (fresh : gate ∉ s.marks ++ batch) :
    Trigger sys (advance sys s batch) gate ↔
      ∃ k i, sys.visit k i gate ∧ i ∈ pulses (sys.rows k) (s.counts k) batch := by
  constructor
  · rintro ⟨k, i, v, many⟩
    rcases many_iff.mp many with old | hit
    · exact (fresh (processed gate ⟨k, i, v, old⟩)).elim
    · exact ⟨k, i, v, hit⟩
  · rintro ⟨k, i, v, hit⟩
    exact ⟨k, i, v, many_iff.mpr (.inr hit)⟩

/-- Any schedule may recompute a group from scratch or use its previous
solution. A gate may be added only if already justified by the prior
state. Finality requires checking for missing enabled gates. -/
inductive Run (initial : List Nat) : State Key → Prop
  | start (counts : Key → Counts) (cold : ∀ k, Least (sys.rows k) initial (counts k)) :
      Run initial ⟨initial, counts⟩
  | step {s} (prev : Run initial s) (batch : List Nat)
      (licensed : ∀ i ∈ batch, Trigger sys s i) (next : Key → Counts)
      (computed : ∀ k, next k = update (sys.rows k) (s.counts k) batch ∨
        Least (sys.rows k) (s.marks ++ batch) (next k)) :
      Run initial ⟨s.marks ++ batch, next⟩

variable {sys} {initial : List Nat} {s t : State Key}

theorem Run.solved (run : Run sys initial s) :
    initial ⊆ s.marks ∧ ∀ k, Least (sys.rows k) s.marks (s.counts k) := by
  induction run with
  | start counts cold => exact ⟨List.Subset.refl _, cold⟩
  | step _ batch _ next computed ih =>
    refine ⟨fun _ h => List.mem_append_left _ (ih.1 h), fun k => ?_⟩
    rcases computed k with hit | fresh
    · change Least _ _ (next k)
      rw [hit]
      exact update_least (ih.2 k) batch
    · exact fresh

private theorem lower (a : Least p marks c) (b : Least p extra d)
    (le : marks ⊆ extra) : ∀ i, c i ≤ d i :=
  a.least _ ⟨b.rows, fun j m => b.marked j (le m)⟩

theorem Run.subset_stable (run : Run sys initial s) (other : Run sys initial t)
    (stable : Stable sys t) : s.marks ⊆ t.marks := by
  induction run with
  | start => exact other.solved.1
  | step prev _ licensed _ _ ih =>
    intro i mem
    rcases List.mem_append.mp mem with old | added
    · exact ih old
    obtain ⟨k, action, visit, yes⟩ := licensed i added
    have bound := lower (prev.solved.2 k) (other.solved.2 k) ih action
    exact stable i ⟨k, action, visit, Nat.le_trans yes bound⟩

/-- A quiescent sequence of delta waves and a quiescent sequence of
cold recomputations have the same gates and counts. Their intermediate
states, batching, visit order and number of passes need not agree. -/
theorem final_exact (left : Run sys initial s) (right : Run sys initial t)
    (a : Stable sys s) (b : Stable sys t) :
    (∀ i, i ∈ s.marks ↔ i ∈ t.marks) ∧ s.counts = t.counts := by
  have st := left.subset_stable right b
  have ts := right.subset_stable left a
  refine ⟨fun _ => ⟨fun h => st h, fun h => ts h⟩, ?_⟩
  exact funext fun k => funext fun i => Nat.le_antisymm
    (lower (left.solved.2 k) (right.solved.2 k) st i)
    (lower (right.solved.2 k) (left.solved.2 k) ts i)

/-- One round may select all enabled gates or a smaller batch. A
nonempty batch must make progress in the finite set of registered gates.
An empty batch is allowed only when no gate is missing. -/
structure Schedule (sys : System Key) where
  gates : List Nat
  pick : State Key → List Nat
  valid : ∀ s i, i ∈ pick s → Trigger sys s i
  progress : ∀ s, pick s ≠ [] → ∃ i ∈ pick s, i ∈ gates ∧ i ∉ s.marks
  done : ∀ s, pick s = [] → Stable sys s

def drain (schedule : Schedule sys) : Nat → State Key → State Key
  | 0, s => s
  | n + 1, s =>
    let batch := schedule.pick s
    if batch = [] then s else drain schedule n (advance sys s batch)

private theorem finish (schedule : Schedule sys) (fuel : Nat) (left : List Nat)
    (enough : left.length ≤ fuel)
    (covered : ∀ i ∈ schedule.gates, i ∉ s.marks → i ∈ left)
    (run : Run sys initial s) :
    Run sys initial (drain schedule fuel s) ∧ Stable sys (drain schedule fuel s) := by
  induction fuel generalizing s left with
  | zero =>
    refine ⟨run, schedule.done _ ?_⟩
    apply Decidable.byContradiction
    intro work
    obtain ⟨i, _, gate, fresh⟩ := schedule.progress s work
    have mem := covered i gate fresh
    have := List.length_pos_of_mem mem
    omega
  | succ fuel ih =>
    rw [drain]
    split
    · exact ⟨run, schedule.done _ ‹_›⟩
    · rename_i work
      obtain ⟨i, added, gate, fresh⟩ := schedule.progress s work
      apply ih (left.erase i)
      · rw [List.length_erase_of_mem (covered i gate fresh)]
        omega
      · intro j known missing
        have ne : j ≠ i := by
          intro eq
          subst j
          exact missing (List.mem_append_right _ added)
        exact (List.mem_erase_of_ne ne).mpr
          (covered j known fun m => missing (List.mem_append_left _ m))
      · exact Run.step run (schedule.pick s) (schedule.valid s) _ (fun _ => .inl rfl)

/-- With a progressing scheduler, one round per registered gate suffices
to reach a state to which `final_exact` applies. -/
theorem drain_exact (schedule : Schedule sys) (run : Run sys initial s) :
    let out := drain schedule schedule.gates.length s
    Run sys initial out ∧ Stable sys out :=
  finish schedule _ schedule.gates (Nat.le_refl _) (fun _ m _ => m) run

namespace Example

-- A seeded choice inside a cycle, a disconnected loop with no seed,
-- and ordinary parallel edges already contributing twice.
def rows : Graph := [
  ⟨0, 1, false, false, []⟩, ⟨1, 1, true, false, [0, 2]⟩,
  ⟨2, 0, false, false, [1]⟩, ⟨3, 0, false, false, [3]⟩,
  ⟨4, 0, false, false, [0, 0]⟩]

def before : Counts := fun i => if i < 3 then 1 else if i = 4 then 2 else 0

theorem cycle :
    rows.map (fun g => demand g before) = [1, 1, 1, 0, 2] ∧
    (List.range 5).map (update rows before [0, 3, 4]) = [2, 2, 2, 0, 2] := by
  decide +kernel

end Example

end Yulang.VisitDeltas
