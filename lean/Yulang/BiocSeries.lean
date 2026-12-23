import Yulang.BiocSummaries
import Yulang.BiocExchange

/-! Prefix states, sparse differences and selected groups. The input
axis has finite extent and any requested positions have been validated. -/
namespace Yulang.BiocSeries

variable {A B S : Type}

-- Emit the updated state, starting after the initial state.
def scan (step : S → A → S) (emit : S → B) (s : S) : List A → List B
  | [] => []
  | x :: xs => emit (step s x) :: scan step emit (step s x) xs

theorem scan_length (step : S → A → S) (emit : S → B) (s : S) (xs : List A) :
    (scan step emit s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

theorem scan_at (step : S → A → S) (emit : S → B) (s : S)
    (xs : List A) (i : Nat) (h : i < xs.length) :
    (scan step emit s xs)[i]? = some (emit ((xs.take (i+1)).foldl step s)) := by
  induction xs generalizing s i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [scan, ih _ i (by simpa using h)]

-- BiocExchange.fill_exact applies to these values and any same-size buffer.
theorem scan_fill (step : S → A → S) (emit : S → B) (s : S)
    (xs : List A) (buf : List B) (h : xs.length = buf.length) :
    (scan step emit s xs).foldl BiocExchange.put (0, buf) = (xs.length, scan step emit s xs) := by
  rw [BiocExchange.fill_exact _ _ ((scan_length step emit s xs).trans h), scan_length]

-- A step may consume more than one draw. It passes its final state to
-- the next input, and emits exactly one value at the current position.
def emitSteps (step : S → A → S × B) (s : S) : List A → S × List B
  | [] => (s, [])
  | x :: xs =>
      let y := step s x
      let more := emitSteps step y.1 xs
      (more.1, y.2 :: more.2)

def appendStep (step : S → A → S × B) (p : S × List B) (x : A) :=
  let y := step p.1 x
  (y.1, p.2 ++ [y.2])

theorem emit_order (step : S → A → S × B) (s : S) (xs : List A) (prior : List B) :
    xs.foldl (appendStep step) (s,prior) =
      ((emitSteps step s xs).1, prior ++ (emitSteps step s xs).2) := by
  induction xs generalizing s prior with
  | nil => simp [emitSteps]
  | cons x xs ih => simp [appendStep, emitSteps, ih, List.append_assoc]

theorem emit_blocks (step : S → A → S × B) (s : S) (xs ys : List A) :
    let left := emitSteps step s xs
    let right := emitSteps step left.1 ys
    emitSteps step s (xs ++ ys) = (right.1, left.2 ++ right.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [emitSteps, ih]

theorem emit_position (step : S → A → S × B) (s : S) (xs : List A) (buf : List B)
    (h : xs.length = buf.length) :
    (emitSteps step s xs).2.foldl BiocExchange.put (0, buf) =
      (xs.length, (emitSteps step s xs).2) := by
  have count : ∀ a : S, (emitSteps step a xs).2.length = xs.length := by
    clear h
    induction xs with
    | nil => intro; rfl
    | cons x xs ih => intro; simp [emitSteps, ih]
  rw [BiocExchange.fill_exact _ _ ((count s).trans h), count]

-- Each paired observation comes from the very same draw.
theorem paired_positions (ids : List Nat) (x : Nat → A) (y : Nat → B) :
    (ids.map x).zip (ids.map y) = ids.map (fun i => (x i, y i)) := by
  induction ids <;> simp_all

theorem lag_bounds (n lag i : Nat) :
    i < n - lag ↔ i + lag < n := by omega

theorem lag_target (n lag j : Nat) (lo : lag ≤ j) (hi : j < n) :
    j-lag < n-lag ∧ j-lag+lag = j := by omega

variable {K : Type} [Lean.Grind.CommRing K]

def diff (lag : Nat) (x : Nat → K) (i : Nat) := x (i+lag) - x i

-- Splitting each value into a shifted positive contribution and a
-- negative one gives a union of at most the two sorted supports.
theorem outside (lag i : Nat) (x : Nat → K) (a : x i = 0) (b : x (i+lag) = 0) :
    diff lag x i = 0 := by unfold diff; rw [a,b]; grind

theorem combine (lag i : Nat) (x : Nat → K) :
    diff lag x i = (-x i) + x (i+lag) := by unfold diff; grind

theorem columns (lag i j : Nat) (x : Nat → Nat → K) :
    diff lag (fun r => x r j) i = (fun r c => x (r+lag) c - x r c) i j := rfl

def iterate (lag : Nat) (x : Nat → K) : Nat → Nat → K
  | 0 => x
  | k+1 => diff lag (iterate lag x k)

theorem difference_order (x : Nat → K) (lag k j : Nat) :
    iterate lag x (k+j) = iterate lag (iterate lag x k) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (diff lag) ih

theorem second_difference (x : Nat → K) (i : Nat) :
    iterate 1 x 2 i = x (i+2) - 2*x (i+1) + x i := by
  simp only [iterate, diff]
  grind

theorem rescale_square (b y x : K) (h : b*y = x) :
    (b*b)*(y*y) = x*x := by rw [← h]; grind

theorem carried_product (x y scale normal : K) (h : y = scale*normal) :
    x*y = (x*normal)*scale := by rw [h]; grind

-- The ordered group is a list, so repeating one index also repeats the
-- selected contribution. Neither a complete row nor a disjoint partition
-- of the source is required.
theorem select_groups (xs : List (List Nat)) (read : Nat → A) (f : List A → B) :
    (xs.map (List.map read)).map f = xs.map fun ids => f (ids.map read) := by
  simp [Function.comp_def]

theorem table_zeros {A : Type} [DecidableEq A] (x z : A) (xs : List A) (n : Nat) :
    (xs ++ List.replicate n z).count x = xs.count x + (if x = z then n else 0) := by
  by_cases h : x = z
  · simp [h]
  · have miss : x ∉ List.replicate n z := by simp [h]
    simp [h, List.count_eq_zero_of_not_mem miss]

end Yulang.BiocSeries
