import Std

/-! Local calculations for prototype-based clustering. These statements
    concern one coordinate and exact arithmetic, with the assignments at
    the beginning of a batch or epoch held fixed. -/
namespace Yulang.BiocPrototypes

variable {K : Type} [Lean.Grind.CommRing K]

-- A minibatch keeps a snapshot for classification. Updating the running
-- mean of a selected unit must preserve its count-weighted sum.
def blend (x y t : K) := x + t * (y - x)

theorem mean_step (n x y t : K) (rate : (n + 1) * t = 1) :
    (n + 1) * blend x y t = n * x + y := by
  unfold blend
  grind

theorem opposite_sign_step (x y t : K) :
    (1 - t) * x + t * y = blend x y t := by
  unfold blend
  grind

def collect (c : Nat) (assign : I → Nat) (coordinate : I → K) :
    List I → Nat × K
  | [] => (0, 0)
  | i :: is =>
    let rest := collect c assign coordinate is
    if assign i = c then (rest.1 + 1, rest.2 + coordinate i) else rest

-- Splitting within the same batch does not affect the two totals when
-- both parts use the same assignments. A new batch can change them.
theorem collect_append (c : Nat) (assign : I → Nat) (coordinate : I → K)
    (xs ys : List I) :
    collect c assign coordinate (xs ++ ys) =
      ((collect c assign coordinate xs).1 + (collect c assign coordinate ys).1,
       (collect c assign coordinate xs).2 + (collect c assign coordinate ys).2) := by
  induction xs with
  | nil => apply Prod.ext <;> simp [collect] <;> grind
  | cons x xs ih =>
    by_cases h : assign x = c <;> simp [collect, h, ih] <;> grind

-- K-means++ scales all minimum distances by a common maximum before
-- squaring. The relative sampling weights are unchanged.
theorem rescaled_weights (x y inv : K) :
    (x * inv) * (x * inv) * (y * y) =
    (y * inv) * (y * inv) * (x * x) := by
  grind

-- In a row of availability plus similarity, the best competing offer
-- can be read from just two distinct positions, even with ties.
theorem competitor [DecidableEq I] (le : T → T → Prop) (score : I → T)
    (first second excluded : I) (distinct : first ≠ second)
    (best : ∀ i, le (score i) (score first))
    (runner : ∀ i, i ≠ first → le (score i) (score second)) :
    let chosen := if excluded = first then second else first
    chosen ≠ excluded ∧ ∀ i, i ≠ excluded → le (score i) (score chosen) := by
  by_cases h : excluded = first
  · subst excluded
    simp only [↓reduceIte]
    exact ⟨Ne.symm distinct, runner⟩
  · simp only [h, ↓reduceIte]
    exact ⟨Ne.symm h, fun i _ => best i⟩

-- Availability excludes the requesting row from the sum of positive
-- off-diagonal responsibilities and includes the diagonal separately.
theorem remove_request (diagonal own others : K) :
    diagonal + ((own + others) - own) = diagonal + others := by
  grind

theorem fixed_message (value damping : K) :
    damping * value + (1 - damping) * value = value := by
  grind

-- Units are numbered by running through the columns of each row.
theorem grid_index (unit width : Nat) :
    width * (unit / width) + unit % width = unit :=
  Nat.div_add_mod unit width

-- A batch SOM first pools the rows assigned to a unit. The neighborhood
-- weight is the same for each of those rows in a fixed epoch.
theorem neighborhood_total (weight count center total : K)
    (pooled : count * center = total) :
    (weight * count) * center = weight * total := by
  grind

theorem combine_units (n m x y z t : K)
    (rate : (n + m) * t = m) (mean : z = blend x y t) :
    (n + m) * z = n * x + m * y := by
  unfold blend at mean
  grind

theorem online_residual (x y alpha weight : K) :
    y - blend x y (alpha * weight) = (1 - alpha * weight) * (y - x) := by
  unfold blend
  grind

end Yulang.BiocPrototypes
