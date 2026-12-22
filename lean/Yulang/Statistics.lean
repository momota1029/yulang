import Std

/-! Pure calculations used by the statistics modules. No model for the
    rounding of binary64 arithmetic or the sampling law is assumed here. -/
namespace Yulang.Statistics

-- A fold over a sequence of files or chunks never needs the flattened column.
theorem chunks {S X : Type} (step : S → X → S) (start : S) (parts : List (List X)) :
    parts.foldl (fun s xs => xs.foldl step s) start = parts.flatten.foldl step start := by
  induction parts generalizing start with
  | nil => rfl
  | cons xs tail ih => simp [List.foldl_append, ih]

-- Drop a pair as a unit. Collecting the two columns after selection preserves
-- their alignment, including in the presence of leading and trailing gaps.
def complete {X Y : Type} : Option X × Option Y → Option (X × Y)
  | (some x, some y) => some (x, y)
  | _ => none

theorem pairs {X Y : Type} (rows : List (Option X × Option Y)) :
    let kept := rows.filterMap complete
    (kept.map Prod.fst).zip (kept.map Prod.snd) = kept := by
  generalize rows.filterMap complete = kept
  induction kept with
  | nil => rfl
  | cons p ps ih => simp [ih]

-- Select an aligned block by a shared list of row indices. This also
-- covers repeated draws, permutations and non-monotone held-out indices.
theorem gather {I X Y : Type} (x : I → X) (y : I → Y) (indices : List I) :
    (indices.map x).zip (indices.map y) = indices.map (fun i => (x i, y i)) := by
  induction indices with
  | nil => rfl
  | cons i is ih => simp [ih]

-- Enumerate the possible sums of positive ranks. Multiplicity matters,
-- since distinct sign assignments can give the same sum, especially at ties.
def signSums : List Nat → List Nat
  | [] => [0]
  | w :: ws =>
    let previous := signSums ws
    previous ++ previous.map (fun s => s + w)

theorem signCount (ws : List Nat) : (signSums ws).length = 2 ^ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [signSums, ih, Nat.pow_succ]; omega

theorem signStep (w target : Nat) (ws : List Nat) :
    (signSums (w :: ws)).count target = (signSums ws).count target +
      if w ≤ target then (signSums ws).count (target - w) else 0 := by
  rw [signSums, List.count_append]
  congr 1
  generalize signSums ws = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
    split <;> grind

section Exact
variable {K : Type} [Lean.Grind.CommRing K]

-- Translation of the origin for a sum of cross products. Taking x = y
-- gives the corresponding identity for a centered sum of squares.
def total (f : X → K) : List X → K
  | [] => 0
  | x :: xs => f x + total f xs

theorem center (x y : X → K) (u v : K) (rows : List X) :
    total (fun r => (x r - u) * (y r - v)) rows =
      total (fun r => x r * y r) rows - u * total y rows - v * total x rows +
        u * v * total (fun _ => (1 : K)) rows := by
  induction rows with
  | nil => simp only [total]; grind
  | cons r rs ih => simp only [total, ih]; grind

-- Two equivalent interpolation forms permit a sign-aware choice for large
-- opposite endpoints. Neither overflow avoidance nor rounding is implied.
theorem interpolate (a b t : K) :
    a + (b-a)*t = (1-t)*a + t*b := by grind

-- The cross term in merging two centered sums of squares. The caller
-- supplies the shift of the first mean, without requiring division in K.
theorem merge (n m delta shift : K) (balance : (n + m) * shift = m * delta) :
    n * (shift * shift) + m * ((delta-shift) * (delta-shift)) =
      n * delta * shift := by
  calc
    _ = n * delta * shift + (shift-delta) * ((n+m)*shift - m*delta) := by grind
    _ = _ := by rw [balance]; grind

end Exact

-- Keep the target inside the search interval when inverting an increasing
-- distribution function. This says nothing about the CDF approximation.
theorem bracket {T : Type} [LE T] [Std.IsLinearOrder T] [DecidableLE T] (f : T → T) (lo hi mid p : T)
    (left : f lo ≤ p) (right : p ≤ f hi) :
    let bounds := if p ≤ f mid then (lo, mid) else (mid, hi)
    f bounds.1 ≤ p ∧ p ≤ f bounds.2 := by
  split
  · exact ⟨left, by assumption⟩
  · exact ⟨Std.le_total.resolve_right (by assumption), right⟩

end Yulang.Statistics
