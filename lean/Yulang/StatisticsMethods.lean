import Std

/-! Properties of statistics methods after the choice of a dictionary.
    Observations are total on the reported range. No rounding, convergence,
    distributional law, or claim about source-level name lookup is assumed. -/
namespace Yulang.Statistics.Methods

-- An Observations dictionary after resolution. Fin excludes out-of-bounds
-- accesses and in particular needs no default element for the empty view.
structure Source (S X : Type) where
  size : S → Nat
  get : (s : S) → Fin (size s) → X

def values (d : Source S X) (s : S) :=
  (List.finRange (d.size s)).map (d.get s)

-- Applying a statistic directly to a list saves materializing a view.
-- The map also covers conversion of the element type (e.g. int to float).
theorem listValues (convert : X → Y) (xs : List X) :
    values ⟨List.length, fun ys i => convert (ys.get i)⟩ xs = xs.map convert := by
  apply List.ext_getElem
  · simp [values]
  · intro i hi hj
    simp [values]

-- The streamed summary visits exactly the same values in the same order,
-- even when step is sensitive to rounding or to the order of the inputs.
theorem stream (d : Source S X) (s : S) (step : A → X → A) (start : A) :
    (List.finRange (d.size s)).foldl (fun a i => step a (d.get s i)) start =
      (values d s).foldl step start := by
  rw [values, List.foldl_map]

-- A draw takes one transition, then converts its uniform variate. The value
-- type of the quantile can differ between continuous and discrete laws.
def draw (step : S → S × U) (quantile : U → X) (s : S) : Nat → S × List X
  | 0 => (s, [])
  | n+1 =>
    let (next, u) := step s
    let (last, xs) := draw step quantile next n
    (last, quantile u :: xs)

theorem inverse (step : S → S × U) (quantile : U → X) (s : S) (n : Nat) :
    draw step quantile s n =
      let (last, us) := draw step id s n
      (last, us.map quantile) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [draw, ih]

theorem continueDraw (step : S → S × U) (quantile : U → X) (s : S) (m n : Nat) :
    draw step quantile s (m+n) =
      let (middle, xs) := draw step quantile s m
      let (last, ys) := draw step quantile middle n
      (last, xs ++ ys) := by
  induction m generalizing s with
  | zero => simp [draw]
  | succ m ih => simp [Nat.succ_add, draw, ih]

end Yulang.Statistics.Methods
