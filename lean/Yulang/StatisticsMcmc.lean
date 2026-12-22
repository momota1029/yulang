import Std

/-! Deterministic algebra only. These statements concern the update map,
not ergodicity, reversibility of a numerical chain, or convergence. -/
namespace Yulang.Statistics.Mcmc

variable {K : Type} [Lean.Grind.CommRing K]

def kick (p half gradient : K) := p + half*gradient
def drift (x step p : K) := x + step*p

theorem leapfrogReturn (p x half step g₀ g₁ : K) :
    let r := kick p half g₀
    let y := drift x step r
    let t := kick r half g₁
    let s := kick (-t) half g₁
    drift y step s = x ∧ kick s half g₀ = -p := by
  simp only [kick, drift]
  constructor <;> grind

def logRatio (start finish kineticStart kineticFinish : K) :=
  finish-start+kineticStart-kineticFinish

theorem antisymmetric (a b u v : K) :
    logRatio a b u v = -logRatio b a v u := by unfold logRatio; grind

theorem additiveConstant (a b u v c : K) :
    logRatio (a+c) (b+c) u v = logRatio a b u v := by unfold logRatio; grind

theorem symmetricProposal (a b u : K) :
    logRatio a b u u = b-a := by unfold logRatio; grind

theorem splitLength (n : Nat) : 2 * (n / 2) + n % 2 = n := by omega

theorem splitDisjoint (n i : Nat) (h : i < n / 2) : i < n - n / 2 := by omega

theorem pairSum (a b tail : K) :
    2 * (1+a+b) - 1 + tail = 1 + 2*a + 2*b + tail := by grind

end Yulang.Statistics.Mcmc
