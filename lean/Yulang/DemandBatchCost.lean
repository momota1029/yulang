import Yulang.DemandEliminate

/-!
# Counting batch tests before and after short-circuiting

A visit is one call of the batch test on an ok leaf. A fail leaf costs
zero visits. The size of each batch and the work inside its solver are
separate. Equal batches reached along different paths count separately.
-/
namespace Yulang.Demand.Circuit

open Inference (Comp)
open SignedStructural

variable {α : Type}

/-- Compute block status and path count together in one traversal of the
input circuit, without constructing a potentially exponential search. -/
private def batchProfile : Circuit α → Bool × Nat
  | .yes | .atom _ => (true, 1)
  | .no => (false, 0)
  | .both p q =>
    let (a, n) := batchProfile p
    let (b, m) := batchProfile q
    (a && b, n * m)
  | .either p q =>
    let (a, n) := batchProfile p
    let (b, m) := batchProfile q
    (false, if a && b then 1 else n + m)

def paths (p : Circuit α) : Nat := (batchProfile p).2

private theorem isBlock (p : Circuit α) (tail : List α) :
    (batchProfile p).1 = (p.block tail).isSome := by
  induction p generalizing tail with
  | both p q ip iq =>
    simp only [batchProfile, block, iq tail]
    cases q.block tail with
    | none => simp
    | some xs => simp [ip xs]
  | _ => simp [batchProfile, block]

@[simp] theorem paths_yes : paths (.yes : Circuit α) = 1 := rfl
@[simp] theorem paths_no : paths (.no : Circuit α) = 0 := rfl
@[simp] theorem paths_atom (a : α) : paths (.atom a) = 1 := rfl

theorem paths_both (p q : Circuit α) :
    paths (.both p q) = paths p * paths q := by
  simp only [paths, batchProfile]

theorem paths_block {p : Circuit α} {tail xs : List α} (h : p.block tail = some xs) :
    paths p = 1 := by
  induction p generalizing tail xs with
  | yes | atom => rfl
  | no | either => simp [block] at h
  | both p q ip iq =>
    obtain ⟨ys, r, l⟩ := Option.bind_eq_some_iff.mp h
    rw [paths_both, ip l, iq r, Nat.one_mul]

theorem paths_either (p q : Circuit α) (h : p.block [] = none ∨ q.block [] = none) :
    paths (.either p q) = paths p + paths q := by
  simp only [paths, batchProfile, isBlock p [], isBlock q []]
  rcases h with left | right
  · simp [left]
  · simp [right]

theorem paths_either_block {p q : Circuit α} {xs ys : List α}
    (hp : p.block [] = some xs) (hq : q.block [] = some ys) :
    paths (.either p q) = 1 := by
  simp [paths, batchProfile, isBlock p [], isBlock q [], hp, hq]

/-- A direct specification by the full search tree. -/
def okLeaves : Search Bool (Batch α) → Nat
  | .fail => 0
  | .ok _ => 1
  | .step f => okLeaves (f true) + okLeaves (f false)

private theorem bind_count (p : Search Bool (Batch α))
    (f : Batch α → Search Bool (Batch α)) (n : Nat) (h : ∀ b, okLeaves (f b) = n) :
    okLeaves (p.bind f) = okLeaves p * n := by
  induction p with
  | fail | ok => simp [Search.bind, okLeaves, h]
  | step next ih => simp only [Search.bind, okLeaves, ih, Nat.add_mul]

/-- The number of ok leaves is independent of the initial batch. -/
theorem paths_exact (p : Circuit α) (b : Batch α) : okLeaves (p.batches b) = paths p := by
  induction p generalizing b with
  | yes | no | atom => rfl
  | both p q ip iq =>
    rw [batches, bind_count _ _ _ iq, ip, paths_both]
  | either p q ip iq =>
    rw [batches]
    cases lp : p.block [] with
    | none =>
      simp [okLeaves, ip, iq, paths_either p q (.inl lp)]
    | some xs =>
      cases lq : q.block [] with
      | none => simp [okLeaves, ip, iq, paths_either p q (.inr lq)]
      | some ys => simp [okLeaves, paths_either_block lp lq]

/-- Follow the same branch order as anyBatch. Compute each visited
subtree's result and counter together, stopping on the first success. -/
def measureBatches (test : Batch α → Bool) : Search Bool (Batch α) → Bool × Nat
  | .fail => (false, 0)
  | .ok b => (test b, 1)
  | .step f =>
    let (hit, n) := measureBatches test (f true)
    if hit then (true, n) else
      let (answer, m) := measureBatches test (f false)
      (answer, n + m)

theorem measureBatches_exact (test : Batch α → Bool) (p : Search Bool (Batch α)) :
    (measureBatches test p).1 = anyBatch test p ∧
    (measureBatches test p).2 ≤ okLeaves p ∧
    (anyBatch test p = false → (measureBatches test p).2 = okLeaves p) := by
  induction p with
  | fail | ok => exact ⟨rfl, Nat.le_refl _, fun _ => rfl⟩
  | step f ih =>
    obtain ⟨left, lhs, rejectL⟩ := ih true
    obtain ⟨right, rhs, rejectR⟩ := ih false
    simp only [measureBatches, anyBatch, okLeaves, left, right]
    cases h : anyBatch test (f true) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, true_and]
      exact ⟨Nat.add_le_add lhs rhs, fun bad => by rw [rejectL h, rejectR bad]⟩
    | true => simp [Nat.le_add_right_of_le lhs]

variable {d : Nat} {K ι : Type} [DecidableEq K]
local notation "B" => Bound ι (Comp (model d K))

def solveCounted (g : Flow ι) (p : Circuit B) : Bool × Nat :=
  measureBatches (Batch.solve g) (p.batches {})

def visits (g : Flow ι) (p : Circuit B) : Nat := (p.solveCounted g).2

theorem solveCounted_exact (g : Flow ι) (p : Circuit B) :
    (p.solveCounted g).1 = p.solve g :=
  (measureBatches_exact _ _).1

theorem visits_le (g : Flow ι) (p : Circuit B) : visits g p ≤ paths p := by
  rw [← paths_exact p {}]
  exact (measureBatches_exact (Batch.solve g) _).2.1

theorem visits_eq_of_reject {g : Flow ι} {p : Circuit B} (h : p.solve g = false) :
    visits g p = paths p := by
  rw [← paths_exact p {}]
  exact (measureBatches_exact (Batch.solve g) _).2.2 h

end Yulang.Demand.Circuit
