import Std

/-! Local identities for random-walk clustering, on exact inputs. The
    hypotheses describe a column, a pair of groups, or a frontier. -/
namespace Yulang.BiocWalktrap

variable {K : Type} [Lean.Grind.CommRing K]

-- The extra loop has the mean incident weight, so its probability
-- does not depend on the total incident weight.
theorem hold_share (edges weight loop inv : K)
    (mean : edges * loop = weight)
    (normalized : (weight + loop) * inv = 1) :
    (edges + 1) * (loop * inv) = 1 := by
  grind

theorem column_total (p loop other : K) (normalized : loop + other = 1) :
    p * loop + p * other = p := by
  grind

-- Advancing two groups and then averaging agrees with advancing the
-- pooled distribution, coordinate by coordinate.
theorem transition_average (x₁ y₁ x₂ y₂ u v a b : K) :
    a * (x₁ * u + y₁ * v) + b * (x₂ * u + y₂ * v) =
      (a * x₁ + b * x₂) * u + (a * y₁ + b * y₂) * v := by
  grind

-- At a fixed destination, the increase in within-group squared error
-- factors through the difference of the two group means.
theorem merge_cost (a b x y z : K)
    (pooled : (a + b) * z = a * x + b * y) :
    (a + b) * (a * (x - z) * (x - z) + b * (y - z) * (y - z)) =
      a * b * (x - y) * (x - y) := by
  grind

-- When two adjacent communities contract, only their common incident
-- edges are combined. Neither the centroid nor the size of an untouched
-- neighbor changes.
def neighbors (linked : Nat → Nat → Prop) (group : List Nat) (x : Nat) :=
  ∃ y ∈ group, linked y x

theorem pooled_support (linked : Nat → Nat → Prop) (a b : List Nat) (x : Nat) :
    neighbors linked (a ++ b) x ↔ neighbors linked a x ∨ neighbors linked b x := by
  simp [neighbors, or_and_right, exists_or]

theorem modularity_merge (internal expected a b edge r : K) :
    internal + 2 * edge - r * (expected - a * a - b * b + (a + b) * (a + b)) =
      (internal - r * expected) + 2 * (edge - r * a * b) := by
  grind

-- The heap represents the minimum among candidates. If both child
-- branches are lower-bounded by the parent then so is their union.
theorem root_minimum {T : Type} (le : T → T → Prop) (root : T) (l r : List T)
    (left : ∀ x ∈ l, le root x) (right : ∀ x ∈ r, le root x) :
    ∀ x ∈ l ++ r, le root x := by
  intro x h
  rcases List.mem_append.mp h with hl | hr
  · exact left x hl
  · exact right x hr

end Yulang.BiocWalktrap
