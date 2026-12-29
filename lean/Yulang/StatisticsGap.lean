import Std

/-! Exact operations used by the gap statistic. In each coordinate the
    order-two pair sum has a linear-time centered form, even with ties.
    These lemmas do not assume a particular clustering algorithm. -/
namespace Yulang.Statistics.Gap

variable {K : Type} [Lean.Grind.CommRing K]

def mass (xs : List K) := (xs.map (fun _ => (1:K))).sum

def squares (xs : List K) := (xs.map (fun x => x*x)).sum

def about (m : K) (xs : List K) := (xs.map (fun x => (x-m)*(x-m))).sum

def pairs : List K → K
  | [] => 0
  | x :: xs => about x xs + pairs xs

theorem shift (m : K) (xs : List K) :
    about m xs = squares xs - 2*m*xs.sum + mass xs*m*m := by
  induction xs with
  | nil => simp [about, squares, mass] <;> grind
  | cons x xs ih =>
    change (x-m)*(x-m) + about m xs = _
    rw [ih]
    simp only [squares, List.map_cons, List.sum_cons, mass]
    grind

theorem pair_sum (xs : List K) :
    pairs xs = mass xs*squares xs - xs.sum*xs.sum := by
  induction xs with
  | nil => simp [pairs, squares, mass] <;> grind
  | cons x xs ih =>
    rw [pairs, ih, shift]
    simp only [squares, List.map_cons, List.sum_cons, mass]
    grind

theorem centered (m : K) (xs : List K) (h : mass xs*m = xs.sum) :
    pairs xs = mass xs*about m xs := by
  rw [pair_sum, shift]
  grind

-- A common change of units adds the same constant to log W on all
-- replicates and the observed data, leaving the resulting gap unchanged.
theorem log_shift (reference observed offset : K) :
    (reference+offset)-(observed+offset) = reference-observed := by grind

theorem error_square (b se variance : K) (h : b*se*se = (b+1)*variance) :
    b*(se*se-variance) = variance := by grind

-- The first member reaching a fixed score threshold is unchanged
-- after an additive shift. This applies after the peak is chosen.
def seek (cutoff : Int) : List Int → Nat
  | [] => 0
  | x :: xs => if x ≥ cutoff then 0 else seek cutoff xs + 1

theorem first_qualifying (x t : Int) (xs : List Int) (ok : x ≥ t) :
    seek t (x::xs) = 0 := by simp [seek, ok]

theorem translated (xs : List Int) (t a : Int) :
    seek (t+a) (xs.map (·+a)) = seek t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, seek, ih]
    split <;> split <;> omega

end Yulang.Statistics.Gap
