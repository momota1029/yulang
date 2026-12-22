import Std

/-! Identities behind distribution summaries and placement on the page,
with exact arithmetic and the stated nonzero-width witnesses. -/
namespace Yulang.Statistics.PlotData

variable {K : Type} [Lean.Grind.CommRing K]

theorem normalizedArea (width height total count : K)
    (h : height*(width*total) = count) :
    (width*height)*total = count := by grind

theorem endpoint (low high : K) :
    low + (high-low)*1 = high := by grind

theorem quartileLine (x₁ x₃ y₁ y₃ m : K) (h : m*(x₃-x₁) = y₃-y₁) :
    (y₁-m*x₁) + m*x₃ = y₃ := by grind

theorem symmetricFences (lower upper k : K) :
    (lower-k*(upper-lower))+(upper+k*(upper-lower)) = lower+upper := by grind

theorem rankJump (before ties after n : Nat) (h : before + ties + after = n) :
    before + ties ≤ n ∧ before + ties - before = ties := by omega

theorem reversedRank (i n : Nat) (h : i < n) : i+1+(n-i) = n+1 := by omega

theorem anchoredTick (origin delta step : K) :
    (origin+delta)*step = origin*step + delta*step := by grind

end Yulang.Statistics.PlotData
