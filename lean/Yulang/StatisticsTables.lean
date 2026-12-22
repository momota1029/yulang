import Std

/-! The table layer uses exact keys, explicit presence masks and row indices.
    A validated rectangular layout and equality-preserving group codes are
    inputs. Parsing, hashing and floating-point rounding are outside the model. -/
namespace Yulang.Statistics.Tables

-- Each lookup returns *all* matching rows in their original order.
-- This condition can hold even when the two tables have duplicate keys.
def join (key : L → K) (lookup : K → List R) (rows : List L) :=
  rows.flatMap fun l => (lookup (key l)).map (fun r => (l, r))

theorem join_eq [DecidableEq K] (left : L → K) (right : R → K)
    (ls : List L) (rs : List R) (lookup : K → List R)
    (index : ∀ k, lookup k = rs.filter (fun r => decide (right r = k))) :
    join left lookup ls =
      (ls.flatMap (fun l => rs.map (fun r => (l,r)))).filter
        (fun p => decide (right p.2 = left p.1)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [join, List.flatMap_cons, List.filter_append] at *
    rw [ih, index]
    congr 1
    clear ih index
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.filter_cons, List.map_cons]; split <;> simp [ih]

-- Values may coincide with the missing placeholder. Only the mask matters.
def impute (fill : X) (entry : Bool × X) := if entry.1 then entry.2 else fill

theorem observed (fill : X) (entries : List (Bool × X)) :
    (entries.filter Prod.fst).map (impute fill) = (entries.filter Prod.fst).map Prod.snd := by
  apply List.map_congr_left
  intro p h
  simp [impute, (List.mem_filter.mp h).2]

-- Selecting the training rows first makes the fill statistic invariant
-- under arbitrary changes to held-out rows.
theorem train_only (ids : List I) (stat : List X → Y) (a b : I → X)
    (eq : ∀ i ∈ ids, a i = b i) :
    stat (ids.map a) = stat (ids.map b) := by
  rw [List.map_congr_left eq]

-- A shared fold assignment partitions *positions*, including repeated
-- measurements with identical payloads.
theorem holdout (k : Nat) (fold : I → Nat) (rows : List I) (i : I) :
    (i ∈ rows.filter (fun j => decide (fold j = k)) ↔ i ∈ rows ∧ fold i = k) ∧
    (i ∈ rows.filter (fun j => decide (fold j ≠ k)) ↔ i ∈ rows ∧ fold i ≠ k) := by
  simp

-- A cyclic numbering of positions balances every consecutive block, so
-- each run of k positions in one stratum contains each fold exactly once.
theorem cycle (start k : Nat) (positive : 0 < k) {i j : Nat} (hi : i < k) (hj : j < k) :
    (start+i) % k = (start+j) % k ↔ i = j := by
  constructor
  · intro eq
    have cancel (x : Nat) (hx : x < k) :
        ((start + x) % k + (k - start % k)) % k = x := by
      rw [Nat.add_comm start x, ← Nat.add_mod_mod x start k, Nat.mod_add_mod,
        Nat.add_assoc, Nat.add_sub_of_le
        (Nat.le_of_lt (Nat.mod_lt start positive))]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    exact (cancel i hi).symm.trans ((congrArg (fun x => (x+(k-start%k))%k) eq).trans (cancel j hj))
  · intro eq; rw [eq]

end Yulang.Statistics.Tables
