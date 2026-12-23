import Yulang.StatisticsWeights

/-!
Row and column reductions. Positions refer to a checked, finite axis.
The identities below concern exact moments, ordered runs and interpolation,
without assuming a correspondence to the floating-point implementation.
-/
namespace Yulang.BiocSummaries

open Statistics.Covariance (total)

variable {K : Type} [Lean.Grind.CommRing K]

def moment (s e : K × K) :=
  (s.1 + e.1 * e.2, s.2 + e.1 * e.2 * e.2)

theorem one_pass (xs : List (K × K)) (a b : K) :
    xs.foldl moment (a,b) =
      (a + total (xs.map fun e => e.1 * e.2),
       b + total (xs.map fun e => e.1 * e.2 * e.2)) := by
  induction xs generalizing a b with
  | nil => simp [total]; grind
  | cons e es ih =>
    simp only [List.foldl_cons, moment, List.map_cons, total, ih]
    grind

-- The total mass and divisor come from the full axis, outside this fold.
theorem stored_moments (keep : K × K → Bool) (xs : List (K × K)) (s : K × K)
    (ok : ∀ e ∈ xs, keep e = false → e.1 * e.2 = 0) :
    (xs.filter keep).foldl moment s = xs.foldl moment s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have rest := fun e h => ok e (List.mem_cons_of_mem x h)
    cases k : keep x with
    | true => simp [k, ih _ rest]
    | false =>
      have h := ok x (by simp) k
      have hz : moment s x = s := by
        cases s
        simp only [moment, h]
        grind
      simp [k, hz, ih _ rest]

-- A sorted run containing the omitted observations can be represented by
-- its mass and boundary weights. The interior positions never change the
-- interpolated value because both adjacent ordinates are equal there.
theorem missing_mass {A : Type} (xs : List A) (mass : A → Int) (keep : A → Bool) :
    (xs.map mass).sum - ((xs.filter keep).map mass).sum =
      ((xs.filter (fun x => !(keep x))).map mass).sum := by
  induction xs with
  | nil => simp
  | cons w ws ih => cases h : keep w <;> simp [h] <;> omega

theorem gap_after_prefix {A : Type} (prior : List A)
    (x : A) (rest kept : List A) (gap : kept.head? ≠ some x) :
    (prior ++ x :: rest)[prior.length]? = some x ∧
    (prior ++ kept)[prior.length]? ≠ some x := by
  simp [List.getElem?_append_right]
  simpa only [List.head?_eq_getElem?] using gap

-- Twice the center position of a mass is 2 times preceding mass plus
-- its own mass. Consecutive centers are separated by the sum of weights.
theorem center_gap (a w v : Int) (hw : 0 < w) (hv : 0 < v) :
    2*a+w < 2*(a+w)+v ∧ 2*(a+w)+v-(2*a+w) = w+v := by omega

theorem run_bounds (a w middle v : Int) (hw : 0 < w) (hv : 0 < v) (hm : 0 ≤ middle) :
    let b := a+w+middle+v
    2*a+w < 2*b-v ∧ 2*b-v = 2*(a+w+middle)+v := by
  dsimp only
  omega

theorem constant_segment (lo hi x target : K) :
    (hi-target)*x + (target-lo)*x = (hi-lo)*x := by grind

theorem shift_interpolation (lo hi a b x u : K)
    (h : (hi-lo)*x = (hi-a)*b + (a-lo)*u) (scale offset : K) :
    (hi-lo)*(scale*x+offset) =
    (hi-a)*(scale*b+offset) + (a-lo)*(scale*u+offset) := by grind

-- A choice of order moves whole observations. Recompute the keys for
-- a second pass (e.g. absolute deviations) on the same retained indices.
theorem ordered_sample {I A : Type} {source ordered : List I}
    (perm : ordered.Perm source) (key : I → A) (mass : I → Nat) :
    (ordered.map fun i => (key i, mass i)).Perm
      (source.map fun i => (key i, mass i)) ∧
    (ordered.map mass).sum = (source.map mass).sum :=
  ⟨perm.map _, (perm.map mass).sum_nat⟩

-- Suppose the target lies between a lower center lo and the first
-- center of a tied run. Its latter center is twice the preceding mass
-- (base) plus the first weight. Cross-multiply the two interpolants to
-- expose precisely the effect of exchanging that weight.
theorem exchange_edge (lo base target u v a b : K) :
    let num := fun w => (base+w-target)*a + (target-lo)*b
    num u*(base+v-lo) - num v*(base+u-lo) = (target-lo)*(b-a)*(v-u) := by
  dsimp
  grind

-- Interpolating back from the upper endpoint is the same affine map
-- in exact arithmetic. Binary64 evaluation order matters for the next pass.
theorem upper_blend (lo hi target delta a b : K) (h : (hi-lo)*delta = target-hi) :
    (hi-lo)*(b + delta*(b-a)) = (hi-target)*a + (target-lo)*b := by grind

-- Treating integer masses as repetitions puts adjacent unit centers
-- exactly one unit on either side of a tied half mass.
theorem repeated_interval (a w target : Int) :
    (2*a < target ∧ target < 2*(a+w)) ↔
    (2*a+1 ≤ target ∧ target ≤ 2*(a+w)-1) := by omega

theorem half_mass (x y a : K) :
    ((2*a+1)-2*a)*x + (2*a-(2*a-1))*y = x+y := by grind

-- At the first strict crossing, the observation to the right of the
-- cut is admissible. The left neighbor is admissible exactly when the
-- two sides carry equal mass. Here "after" excludes the crossing item.
theorem median_cut (prior weight after : Nat)
    (left : 2 * prior ≤ prior + weight + after)
    (right : prior + weight + after < 2 * (prior + weight)) :
    2 * after < prior + weight + after ∧
    (2 * (weight + after) ≤ prior + weight + after ↔ prior = weight + after) := by
  omega

-- In exact arithmetic the two averaging rules agree on a tied cut.
-- Summing normalized binary64 weights may move a cut in either direction.
theorem tied_average (a b x y : K) (tie : a = b) :
    2 * (a*x + b*y) = (a+b)*(x+y) := by
  subst b
  grind

-- A rank inside the virtual run is independent of its allocated size.
theorem virtual_order {A : Type} (xs ys : List A) (z : A) (n i : Nat) :
    (xs ++ List.replicate n z ++ ys)[i]? =
      if i < xs.length then xs[i]? else if i < xs.length+n then some z
      else ys[i-(xs.length+n)]? := by
  split
  · rw [List.append_assoc, List.getElem?_append_left (by omega)]
  · split
    · rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_replicate]
      omega
    · rw [List.getElem?_append_right (by simp; omega)]
      simp

-- Truth of existential/universal equality queries follows from the count.
theorem any_hit {A : Type} (p : A → Bool) (xs : List A) :
    (xs.any p = true) ↔ 0 < xs.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem all_hit {A : Type} (p : A → Bool) (xs : List A) :
    (xs.all p = true) ↔ xs.countP p = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bound := List.countP_le_length (p := p) (l := xs)
    cases h : p x <;> simp [h, ih] <;> omega

theorem picks {A : Type} (rows : List Nat) (select : Nat → Nat) (read : Nat → Nat → A) :
    (rows.map fun i => (i, select i)).map (fun e => read e.1 e.2) =
      rows.map fun i => read i (select i) := by simp [Function.comp_def]

-- On a long axis, multiplying in Nat before division avoids rounding the
-- logical length. A nonzero remainder always has a right-hand neighbor.
theorem type7_bounds (last p d : Nat) (hd : 0 < d) (hp : p ≤ d) :
    let h := last*p
    h/d ≤ last ∧ h % d < d ∧ h/d*d + h % d = h ∧
      (h % d ≠ 0 → h/d + 1 ≤ last) := by
  dsimp
  have bound := Nat.mul_le_mul_left last hp
  have divBound : last*p/d ≤ last := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    omega
  have split : last*p/d*d + last*p % d = last*p := by
    rw [Nat.mul_comm _ d, Nat.div_add_mod]
  refine ⟨divBound, Nat.mod_lt _ hd, split, ?_⟩
  intro nonzero
  by_cases eq : last*p/d = last
  · rw [eq] at split
    omega
  · omega

theorem type7_blend (left right d r : Int) :
    (d-r)*left + r*right = d*left + r*(right-left) := by grind

end Yulang.BiocSummaries
