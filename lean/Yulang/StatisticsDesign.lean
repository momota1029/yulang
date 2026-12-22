import Std

/-! Exact identities for row-wise interactions and treatment coding. -/
namespace Yulang.Statistics.Design

variable {K : Type} [Lean.Grind.CommRing K]

def interactions (a b : List K) : List K :=
  b.flatMap fun y => a.map fun x => x * y

theorem dimensions (a b : List K) :
    (interactions a b).length = a.length * b.length := by
  induction b with
  | nil => simp [interactions]
  | cons y rest ih =>
    simp only [interactions, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.mul_succ] at *
    omega

theorem zeroBlock (a : List K) :
    interactions a [0] = List.replicate a.length 0 := by
  induction a with
  | nil => simp [interactions]
  | cons x xs ih =>
    have h : x * 0 = 0 := by grind
    simp [interactions, List.replicate_succ, h] at *
    exact ih

theorem identityBlock (a : List K) :
    interactions a [1] = a := by
  have h (x : K) : x * 1 = x := by grind
  simp [interactions, h]

theorem rowwise (evaluate : X → Y) (rows rest : List X) :
    (rows ++ rest).map evaluate = rows.map evaluate ++ rest.map evaluate := by simp

def treatment (a b c d x indicator : K) := a+b*x+c*indicator+d*(x*indicator)

theorem baseline (a b c d x : K) :
    treatment a b c d x 0 = a+b*x := by unfold treatment; grind

theorem other (a b c d x : K) :
    treatment a b c d x 1 = (a+c)+(b+d)*x := by unfold treatment; grind

theorem slopeDifference (a b c d x t : K) :
    (treatment a b c d (x+t) 1-treatment a b c d x 1) -
    (treatment a b c d (x+t) 0-treatment a b c d x 0) = d*t := by
  unfold treatment
  grind

end Yulang.Statistics.Design
