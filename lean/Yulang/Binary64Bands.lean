import Fresh.Number

/-!
# Replacing the binary64 search by a local interval

`reference` is the unsigned rank used by the existing nearest-even
specification, with the next rank after the last finite value denoting
infinity. `from_bracket` is also valid at overflow. `band` linearizes
the spacing of adjacent values including subnormals, the transition to
normals, and the carry into the next exponent. The numerator in this
module is measured in units of 2⁻¹⁰⁷⁴.
-/
namespace Yulang.Binary64Bands

open Binary64Rounding
open Binary64Overflow (FiniteRounding)

def grid (d i : Nat) := magnitude i * d

def reference (n d : Nat) : Nat :=
  if FiniteRounding n d then roundedRank n d else finiteLimit

theorem toWord (sign : Bool) (n d : Nat) (pos : 0 < d) :
    (Binary64.toWord (Fresh.Number.binary64 sign n d pos)).val =
      (if sign then 2 ^ 63 else 0) + reference n d := by
  unfold Fresh.Number.binary64 reference
  split
  · simp only [Binary64Overflow.round,ofFiniteRank,Binary64.toWord]
    cases sign <;> simp <;> omega
  · cases sign <;> rfl

private theorem search (n d i : Nat) (pos : 0 < d) (finite : FiniteRounding n d)
    (lo : grid d i ≤ n) (hi : n < grid d (i+1)) :
    floorSearch (grid d) n 0 finiteLimit = i := by
  have strict : ∀ a b, a < b → grid d a < grid d b := weighted_strict d pos
  have s := floorSearch_spec (grid d) n 0 finiteLimit (by decide)
    (by simp [grid,magnitude]) (Binary64Overflow.finiteRounding_upper n d pos finite)
  let j := floorSearch (grid d) n 0 finiteLimit
  have lower : grid d j ≤ n := s.2.2.1
  have upper : n < grid d (j+1) := s.2.2.2
  change j = i
  by_cases a : i < j
  · rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with h | h
    · rw [h] at hi
      omega
    · have := strict _ _ h
      omega
  by_cases b : j < i
  · rcases Nat.eq_or_lt_of_le (show j+1 ≤ i by omega) with h | h
    · rw [h] at upper
      omega
    · have := strict _ _ h
      omega
  omega

theorem sentinel (n d : Nat) (pos : 0 < d) (lo : grid d finiteLimit ≤ n) :
    reference n d = finiteLimit := by
  exact ite_eq_right (fun h => Nat.not_lt_of_ge lo
    (Binary64Overflow.finiteRounding_upper n d pos h))

theorem from_bracket (n d i : Nat) (pos : 0 < d)
    (lo : grid d i ≤ n) (hi : n < grid d (i+1)) :
    reference n d = min finiteLimit (nearest (grid d) n i) := by
  have strict : ∀ a b, a < b → grid d a < grid d b := weighted_strict d pos
  have pick := nearest_endpoints (grid d) n i
  by_cases finite : FiniteRounding n d
  · rw [reference,ite_eq_left finite,roundedRank,roundBracket]
    change nearest (grid d) n (floorSearch (grid d) n 0 finiteLimit) = _
    rw [search _ _ _ pos finite lo hi]
    exact (Nat.min_eq_right (Nat.le_of_lt (by
      have lim := Binary64Overflow.roundedRank_finite n d pos finite
      unfold roundedRank roundBracket at lim
      change nearest (grid d) n (floorSearch (grid d) n 0 finiteLimit) < finiteLimit at lim
      rwa [search _ _ _ pos finite lo hi] at lim))).symm
  rw [reference,ite_eq_right finite]
  apply (Nat.min_eq_left _).symm
  by_cases large : finiteLimit ≤ i
  · omega
  let j := finiteLimit - 1
  have cut : grid d j + grid d finiteLimit ≤ 2 * n := by
    unfold FiniteRounding maxUnits at finite
    rw [Nat.add_mul] at finite
    exact Nat.le_of_not_lt finite
  have adj := strict j finiteLimit (by decide)
  have eq : i = j := by
    have jl : j+1 = finiteLimit := by decide
    by_cases eq : i+1 = j
    · rw [eq] at hi
      omega
    by_cases less : i+1 < j
    · have := strict _ _ less
      omega
    omega
  subst i
  have parity : j % 2 = 1 := by decide
  have jl : j+1 = finiteLimit := by decide
  rw [jl] at hi
  simp only [nearest,distance,parity,jl]
  split <;> omega

abbrev hidden : Nat := 2^52

theorem band (s k : Nat) (lo : s = 0 ∨ hidden ≤ k) (hi : k ≤ 2 * hidden) :
    magnitude (s * hidden + k) = k * 2^s := by
  have hp : 0 < hidden := by decide
  have block (u : Nat) :
      magnitude ((u+1) * hidden) = hidden * 2^u := by
    simp [magnitude,hidden]
  by_cases last : k = 2 * hidden
  · subst k
    rw [show s*hidden + 2*hidden = (s+1+1)*hidden by rw [←Nat.add_mul],block,Nat.pow_succ]
    ac_rfl
  by_cases normal : hidden ≤ k
  · have split : s*hidden + k = hidden*(s+1) + (k-hidden) := by unfold hidden at *;omega
    rw [split,magnitude]
    have lt : k-hidden < hidden := by omega
    rw [Nat.mul_add_div hp,Nat.div_eq_of_lt lt, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    simp [Nat.add_sub_of_le normal]
  · have eq := lo.resolve_right normal
    subst s
    simp [magnitude,Nat.div_eq_of_lt (Nat.lt_of_not_ge normal),
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge normal)]

end Yulang.Binary64Bands
