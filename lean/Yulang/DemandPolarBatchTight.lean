import Yulang.StructuralBatch
import Yulang.DemandPolarTight

/-!
# Batching the accepting arrow family

One comparison of the arrow heads produces two child jobs. Both
children have only top demands. Their answers do not require comparing
the distinct variant labels of the producers.
-/

namespace Yulang.StructuralDecisions.Focus.Tight

open SignedStructural Batch

variable {d : Nat} {K : Type}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K
local notation "A" => T × R × T × R
local notation "J" => Job d K

private def offers (n : Nat) : List A :=
  (List.range (n + 1)).map fun i => (.top, [], .variant i (.base .int), [])

private def demands (m : Nat) : List A :=
  (List.range (m + 1)).map fun j => (.variant j (.base .bool), [], .top, [])

private theorem offer_front (n : Nat) (tail : List T) :
    frontAcc true (source n) tail = (Shape.arrow (offers n)).unpack ++ tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih =>
    change frontAcc true (source n) (offer (n + 1) :: tail) = _
    rw [ih]
    simp [offers, Shape.unpack, List.range_succ (n := n + 1), offer]

private theorem demand_front (m : Nat) (tail : List T) :
    frontAcc false (target m) tail = (Shape.arrow (demands m)).unpack ++ tail := by
  induction m generalizing tail with
  | zero => rfl
  | succ m ih =>
    change frontAcc false (target m) (demand (m + 1) :: tail) = _
    rw [ih]
    simp [demands, Shape.unpack, List.range_succ (n := m + 1), demand]

private theorem parse (f : T → Option A)
    (ok : ∀ z : A, f (.arrow z.1 z.2.1 z.2.2.1 z.2.2.2) = some z) (xs : List A) :
    (Shape.arrow xs).unpack.mapM f = some xs := by
  rw [Shape.unpack]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.mapM_cons, ok]; simp [ih]

private theorem classify {xs : List A} (ne : xs ≠ []) :
    shape (Shape.arrow xs).unpack = some (.arrow xs) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [Shape.unpack, List.map_cons, shape]
    refine Option.map_eq_some_iff.mpr ⟨xs, ?_, rfl⟩
    exact parse _ (fun _ => rfl) xs

private def child (b : Inference.Base) (n m : Nat) : J :=
  ⟨(List.range (n + 1)).map fun i => .variant i (.base b), List.replicate (m + 1) .top⟩

variable [DecidableEq K]

private theorem empty_rows (n m : Nat) :
    rows (List.replicate n ([] : R)) (List.replicate m []) = true := by
  rw [rows_exact]
  intro a h b _
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
  exact row_bottom _

private theorem root_step (n m : Nat) :
    step (⟨[source n], [target m]⟩ : J) =
      .two (child .bool m n) (child .int n m) := by
  have xs : (offers n : List A) ≠ [] := by simp [offers]
  have ys : (demands m : List A) ≠ [] := by simp [demands]
  have lx : (Shape.arrow (offers n) : Shape d K).unpack.isEmpty = false := by
    simp [Shape.unpack, xs]
  have ly : (Shape.arrow (demands m) : Shape d K).unpack.isEmpty = false := by
    simp [Shape.unpack, ys]
  unfold step
  simp only [front, List.foldr_cons, List.foldr_nil, offer_front, demand_front,
    List.append_nil, lx, ly, inspect, Bool.false_or, Bool.false_eq_true, ite_false, classify xs, classify ys]
  simp [splitHeads, settle, child, offers, demands, List.map_const', Function.comp_def, empty_rows]

private theorem child_step (b : Inference.Base) (n m : Nat) :
    step (child b n m : J) = .stop (some true) := by
  have drop (k : Nat) : front false (List.replicate k (.top : T)) = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      exact ih
  simp [step, child, drop]

private theorem child_solve (b : Inference.Base) (n m : Nat) :
    solve (child b n m : J) = some true := by
  rw [solve.eq_def]
  split <;> rename_i e <;> rw [child_step] at e <;> cases e
  rfl

theorem batch_accepts (n m : Nat) :
    Batch.tryCheck (source n : T) (target m) = some true := by
  rw [Batch.tryCheck, solve.eq_def]
  split <;> rename_i e <;> rw [root_step] at e <;> cases e
  simp [child_solve]

private theorem child_visits (b : Inference.Base) (n m : Nat) :
    fullVisits (child b n m : J) = n + m + 2 := by
  rw [fullVisits.eq_def]
  split <;> rename_i e <;> rw [child_step] at e <;> cases e
  simp [Job.visits, child, Batch.visits, Function.comp_def, exposed, List.map_const',
    List.sum_replicate_nat]
  omega

omit [DecidableEq K] in
private theorem root_visits (n m : Nat) :
    (⟨[source n], [target m]⟩ : J).visits = (2 * n + 1) + (2 * m + 1) := by
  simp only [Job.visits, Batch.visits, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  congr 1
  · induction n <;> simp [source, offer, exposed] <;> omega
  · induction m <;> simp [target, demand, exposed] <;> omega

/-- Exact count of exposed heads. This omits row checks, allocation,
and the cost of inspecting the lists that hold each homogeneous batch. -/
theorem batch_visits (n m : Nat) :
    Batch.fullVisits (⟨[source n], [target m]⟩ : J) = 4 * n + 4 * m + 6 := by
  rw [fullVisits.eq_def, root_visits]
  split <;> rename_i e <;> rw [root_step] at e <;> cases e
  rw [child_visits, child_visits]
  change 2 * n + 1 + (2 * m + 1) + (m + n + 2 + (n + m + 2)) = _
  omega

end Yulang.StructuralDecisions.Focus.Tight
