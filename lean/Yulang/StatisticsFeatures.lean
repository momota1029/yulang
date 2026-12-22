import Std

/-! Indexed grouping, fitted transformations and reconstruction. -/
namespace Yulang.Statistics.Features

-- A grouping labels each original row with a group and a position in
-- that group. Row values need not be distinct. The inverse index, rather
-- than equality of values, is what restores order after a transform.
def split (atRow : G → J → I) (x : I → V) := fun g j => x (atRow g j)
def restore (slot : I → G × J) (x : G → J → V) :=
  fun i => x (slot i).1 (slot i).2

theorem alignment (slot : I → G × J) (atRow : G → J → I)
    (indexed : ∀ i, atRow (slot i).1 (slot i).2 = i) (x : I → V) (f : G → V → W) :
    restore slot (fun g j => f g (split atRow x g j)) =
      (fun i => f (slot i).1 (x i)) := by
  funext i
  simp [restore, split, indexed]

-- A chain may be inverted in reverse order when both steps are
-- invertible on the data. Truncating components does not satisfy this
-- assumption in general.
theorem chain (f : X → Y) (g : Y → Z) (s : Y → X) (t : Z → Y)
    (left : Function.LeftInverse s f) (right : Function.LeftInverse t g) :
    Function.LeftInverse (s ∘ t) (g ∘ f) := by
  intro x
  simp [right (f x), left x]

theorem affine {K : Type} [Lean.Grind.CommRing K] (x center scale inv : K)
    (nz : inv * scale = 1) : (x-center)*inv*scale + center = x := by
  calc
    _ = (x-center)*(inv*scale) + center := by grind
    _ = x := by rw [nz]; grind

-- Orthonormal component coordinates satisfy encode (decode z) = z.
-- Reconstructing a point twice then has the same result as once.
theorem projection (encode : V → W) (decode : W → V)
    (axes : Function.LeftInverse encode decode) (x : V) :
    decode (encode (decode (encode x))) = decode (encode x) := by
  rw [axes (encode x)]

-- At a cut, moving the equality boundary from one bin to the next
-- increments the code exactly once for each coincident cut.
theorem cutEquality (bounds : List Nat) (x : Nat) :
    (bounds.filter (· ≤ x)).length =
      (bounds.filter (· < x)).length + (bounds.filter (· == x)).length := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.filter_cons]
    simp only [decide_eq_true_eq, beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

end Yulang.Statistics.Features
