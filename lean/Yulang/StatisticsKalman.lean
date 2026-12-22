import Std

/-! A single scalar innovation, an entry of the Joseph covariance update,
and the conditional expectation step of a backward Gaussian smoother. -/
namespace Yulang.Statistics.Kalman

variable {K : Type} [Lean.Grind.CommRing K]

def correct (a gain observed predicted : K) := a + gain*(observed-predicted)

theorem exactForecast (a gain forecast : K) : correct a gain forecast forecast = a := by
  unfold correct
  grind

theorem missingObservation (a observed predicted : K) :
    correct a 0 observed predicted = a := by unfold correct; grind

def joseph (p i j ci cj state noise : K) :=
  p - i*cj - ci*j + i*j*state + i*j*noise

theorem covariance (p i j ci cj state noise : K)
    (gain : j*(state+noise) = cj) :
    joseph p i j ci cj state noise = p-ci*j := by
  unfold joseph
  grind

theorem orthogonal (gain cross state noise : K) (opt : gain*(state+noise) = cross) :
    cross-gain*state = gain*noise := by grind

theorem predictionError (p gain state noise arbitrary : K)
    (opt : gain * (state + noise) = p) :
    (arbitrary^2 * (state + noise) - 2*arbitrary*p) -
      (gain^2 * (state + noise) - 2*gain*p) = (arbitrary-gain)^2 * (state+noise) := by
  grind

theorem smoother (a gain next prediction : K) :
    correct a gain next prediction = (a - gain*prediction) + gain*next := by
  unfold correct
  grind

theorem processChunk (step : State → X → State) (initial : State) (a b : List X) :
    (a ++ b).foldl step initial = b.foldl step (a.foldl step initial) := by
  simp

end Yulang.Statistics.Kalman
