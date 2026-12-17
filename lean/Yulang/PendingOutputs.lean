import Yulang.RustOutput

/-!
# Which reads survive a later wave of dictionary resolution?

An unresolved projection is a producer, not a value of type `never`.
Its contribution and its predecessors may change when its dictionary is
chosen. Model these changes explicitly. At a resolved producer they must
be unchanged. The model permits arbitrary contributions at unresolved
sites, including non-scalars. The Rust client supplies this frontier;
the theorem does not assume that *every* graph edit is of this form.
-/
namespace Yulang.UnifiedInference.AssociatedBounds.Wave

open SccProjection
open SccProjection.Region (visit Lower)
open Fresh (Base)

variable {ι : Type} {q r : Query ι} {wait : Nat → Bool}

structure Completion (wait : Nat → Bool) (q r : Query ι) : Prop where
  root : r.start = q.start
  caps : r.cap = q.cap
  edges : ∀ i, wait i = false → next r.graph i = next q.graph i
  known : ∀ i, wait i = false → r.terms i = q.terms i

theorem unchanged (wait : Nat → Bool) (q : Query ι) : Completion wait q q :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def Ready (wait : Nat → Bool) (q : Query ι) :=
  ∀ i, Path q.graph q.start i → wait i = false

theorem paths (later : Completion wait q r) (ready : Ready wait q) (i : Nat) :
    Path q.graph q.start i ↔ Path r.graph r.start i := by
  rw [later.root]
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step path edge ih => exact .step ih (by rwa [later.edges _ (ready _ path)])
  · intro h
    induction h with
    | start => exact .start
    | step _ edge ih =>
      rw [later.edges _ (ready _ ih)] at edge
      exact .step ih edge

theorem stable (later : Completion wait q r) (ready : Ready wait q)
    (ξ : ι → Base) (t : Tag) : Denotes q ξ t ↔ Denotes r ξ t := by
  constructor
  · rintro ⟨i, p, v⟩
    exact ⟨i, (paths later ready i).mp p, by rwa [later.known _ (ready _ p)]⟩
  · rintro ⟨i, p, v⟩
    have h := (paths later ready i).mpr p
    rw [later.known _ (ready _ h)] at v
    exact ⟨i, h, v⟩

/-- If nothing is known about a pending contribution, even a non-scalar
is possible. Thus readiness is necessary under this abstraction. -/
theorem must_wait {b : Base} (all : ∀ r, Completion wait q r → Capped r b) :
    Ready wait q := by
  intro i p
  let r := {q with terms := fun j =>
    if (wait j) then Source.fixed ⟨0, true, false⟩ else q.terms j}
  have later : Completion wait q r :=
    ⟨rfl, rfl, fun _ _ => rfl, fun j hj => by simp [r, hj]⟩
  cases h : wait i with
  | false => rfl
  | true =>
    have has : Denotes r r.cap .unit := by
      exact ⟨i, p, by simp [r, h, Source.atChoice, Lower.Has]⟩
    have impossible := all r later _ (cap_admissible _) _ has
    cases b <;> contradiction

theorem fixed {b : Base} :
    (∀ r, Completion wait q r → Fixed r b) ↔ Ready wait q ∧ Fixed q b := by
  constructor
  · intro all
    exact ⟨must_wait (b := b) fun r later ξ ok t => (all r later ξ ok t).mp,
      all q (unchanged wait q)⟩
  · rintro ⟨ready, stop⟩ r later ξ ok t
    rw [later.caps] at ok
    exact (stable later ready ξ t).symm.trans (stop ξ ok t)

theorem capped {b : Base} :
    (∀ r, Completion wait q r → Capped r b) ↔ Ready wait q ∧ Capped q b := by
  constructor
  · intro all
    exact ⟨must_wait all, all q (unchanged wait q)⟩
  · rintro ⟨ready, stop⟩ r later ξ ok t mem
    rw [later.caps] at ok
    exact stop ξ ok t ((stable later ready ξ t).mpr mem)

def step (q : Query ι) (wait : Nat → Bool) (s : Bool × Lazy.State) (i : Nat) :=
  (s.1 || wait i, Lazy.add q s.2 i)

def checked (q : Query ι) (wait : Nat → Bool) :=
  (visit q.graph q.start).foldl (step q wait) (false, Lazy.empty)

private theorem pair (q : Query ι) (wait : Nat → Bool) (xs : List Nat) (s : Bool × Lazy.State) :
    xs.foldl (step q wait) s =
      (s.1 || xs.any wait, xs.foldl (Lazy.add q) s.2) := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih => simp [ih, step, Bool.or_assoc]

theorem separate (q : Query ι) (wait : Nat → Bool) :
    checked q wait = ((visit q.graph q.start).any wait, Lazy.read q) := by
  simp [checked, pair, Lazy.read]

theorem clean (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    (checked q wait).1 = false ↔ Ready wait q := by
  simp [separate, List.any_eq_false, (Region.correct ok inside).exact, Ready]

theorem fixed_iff (ok : Bounded q.graph) (inside : q.start < q.graph.size) (b : Base) :
    ((checked q wait).1 = false ∧ (checked q wait).2.exact = some (atom b)) ↔
    ∀ r, Completion wait q r → Fixed r b := by
  rw [fixed, clean ok inside, separate, ← Lazy.fixed_iff ok inside]

theorem capped_iff (ok : Bounded q.graph) (inside : q.start < q.graph.size) (b : Base) :
    ((checked q wait).1 = false ∧
       (checked q wait).2.greatest.join (atom b) = atom b) ↔
    ∀ r, Completion wait q r → Capped r b := by
  rw [capped, clean ok inside, separate, ← Lazy.capped_iff ok inside]

end Yulang.UnifiedInference.AssociatedBounds.Wave
