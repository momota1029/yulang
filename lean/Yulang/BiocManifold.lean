import Std

/-! Exact local identities used by the neighborhood diagnostics and
    embeddings. Lists of ranks exclude the query and start at one. -/
namespace Yulang.BiocManifold

def loss (k : Nat) (r : List Nat) := (r.map (fun i => i - k)).sum
def outside (k : Nat) (r : List Nat) := (r.filter (fun i => k < i)).length

-- Advance a prefix of neighbors by one. Each old outsider loses one
-- unit of penalty, including an outsider that enters at this step.
theorem advance_loss (k j : Nat) (r : List Nat) :
    loss (k + 1) (r ++ [j]) + outside k r = loss k r + (j - (k + 1)) := by
  have h : loss (k + 1) r + outside k r = loss k r := by
    induction r with
    | nil => simp [loss, outside]
    | cons x xs ih =>
      by_cases hx : k < x <;> simp [loss, outside, hx] at ih ⊢ <;> omega
  simp [loss] at h ⊢
  omega

theorem identical_loss (k : Nat) (r : List Nat) (h : ∀ i ∈ r, i ≤ k) :
    loss k r = 0 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp at h
    simpa [loss, Nat.sub_eq_zero_of_le h.1] using ih h.2

-- Only neighbors outside the second prefix contribute to the loss.
-- Keeping their actual ranks therefore recovers the local penalty.
theorem outside_loss (k : Nat) (r : List Nat) :
    loss k (r.filter (fun i => k < i)) = loss k r := by
  induction r with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : k < i
    · simp [loss, h] at ih ⊢
      exact ih
    · simp [loss, h, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)] at ih ⊢
      exact ih

theorem partition_ranks (k : Nat) (r : List Nat) :
    (r.filter (fun i => i ≤ k)).length + outside k r = r.length := by
  induction r with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : k < i
    · simp [outside, h, Nat.not_le_of_gt h] at ih ⊢
      omega
    · simp [outside, h, Nat.le_of_not_lt h] at ih ⊢
      omega

-- The old prefix contains the new input neighbor exactly when its
-- rank in the output is at most k. The newcomer can also be shared.
theorem advance_shared (k j : Nat) (r : List Nat) :
    ((r ++ [j]).filter (fun i => i ≤ k + 1)).length =
    (r.filter (fun i => i ≤ k)).length +
      (r.filter (fun i => i == k + 1)).length + (if j ≤ k + 1 then 1 else 0) := by
  induction r with
  | nil => by_cases h : j ≤ k + 1 <;> simp [h]
  | cons x xs ih =>
    simp only [List.cons_append, List.filter_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

-- Each row has mandatory neighbors plus a boundary pool. The two
-- pools have h common members. On each side p (resp. q) are mandatory
-- in the other row, f (resp. g) are absent from that row altogether.
-- a and b are the numbers of slots still to fill on the two sides.
def leastExtra (a b f g h : Nat) := (a - f) + (b - g) - h
def mostExtra (a b p q h : Nat) := min a p + min b q + min h (min (a - p) (b - q))

-- l and r hit the opposite mandatory set. u and v are taken from
-- the common pool and exactly w of these match each other.
theorem boundary_limits (a b f g h p q l r u v w : Nat)
    (left : l + u ≤ a) (right : r + v ≤ b)
    (roomL : a ≤ l + u + f) (roomR : b ≤ r + v + g)
    (fixedL : l ≤ p) (fixedR : r ≤ q)
    (cap : u + v ≤ h + w) (wl : w ≤ u) (wr : w ≤ v) :
    leastExtra a b f g h ≤ l + r + w ∧ l + r + w ≤ mostExtra a b p q h := by
  unfold leastExtra mostExtra
  omega

-- For disjoint choices first use the outside slots, then opposite
-- ends of the common pool, then the unavoidable mandatory matches.
theorem boundary_low (a b f g h : Nat) :
    (a - f - h) + (b - g - h) + (min (a - f) h + min (b - g) h - h) =
      leastExtra a b f g h := by
  unfold leastExtra
  omega

-- To maximize matches first hit mandatory neighbors and then fill
-- from the same end of the common pool.
theorem boundary_high (a b p q h : Nat) :
    min a p + min b q + min (min (a - p) h) (min (b - q) h) =
      mostExtra a b p q h := by
  unfold mostExtra
  omega

-- Two growing rank prefixes. Each new match enters in exactly
-- one of two strips, including points new on both sides.
theorem prefix_rectangle (x y a b c d : Nat) (hx : a ≤ c) (hy : b ≤ d) :
    (if x ≤ c ∧ y ≤ d then 1 else 0 : Nat) =
      (if x ≤ a ∧ y ≤ b then 1 else 0) +
      (if a < x ∧ x ≤ c ∧ y ≤ d then 1 else 0) +
      (if b < y ∧ y ≤ d ∧ x ≤ a then 1 else 0) := by
  split <;> split <;> split <;> split <;> omega

-- The k worst ranks n-k .. n-1 give the normalization used by
-- trustworthiness and continuity, where 2*k < n.
theorem worst_loss (n k : Nat) (h : 2*k < n) :
    2 * ((List.range k).map (fun i => n - k + i - k)).sum =
      k * (2*n - 3*k - 1) := by
  have aux (p q : Nat) :
      2 * ((List.range p).map (fun i => q + i)).sum + p = 2*p*q + p*p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
      grind
  have he : (fun i => n - k + i - k) = (fun i => n - 2*k + i) := by
    funext i
    omega
  rw [he]
  have h₁ := aux k (n - 2*k)
  have h₂ : 2*n - 3*k - 1 + 1 = 2*(n - 2*k) + k := by omega
  have h₃ := congrArg (k * ·) h₂
  grind

-- A queue minimum is final if every competing path must pass a
-- frontier vertex with at least that cost and a nonnegative suffix.
theorem settled {P V : Type} (cost : P → Nat) (best : Nat)
    (dist : V → Nat) (frontier : List V)
    (minimum : ∀ v ∈ frontier, best ≤ dist v)
    (crossing : ∀ p, ∃ v ∈ frontier, ∃ tail, dist v + tail ≤ cost p) :
    ∀ p, best ≤ cost p := by
  intro p
  obtain ⟨v, h, t, ht⟩ := crossing p
  exact Nat.le_trans (minimum v h) (Nat.le_trans (Nat.le_add_right _ t) ht)

theorem relax (old cost edge bound : Nat) :
    min old (cost + edge) ≤ bound ↔ old ≤ bound ∨ cost + edge ≤ bound := by
  omega

-- Including a zero-length link can strictly improve a route.
theorem coincident_link (old cost : Nat) (h : cost < old) :
    min old (cost + 0) = cost := by omega

-- For a held-out point, the least cost over outgoing links is
-- attained by a link whose prefix plus stored distance is minimal.
theorem attach {A : Type} (edges : List A) (link route : A → Nat)
    (start : A) (mem : start ∈ edges)
    (best : ∀ a ∈ edges, link start + route start ≤ link a + route a)
    (bound : Nat) :
    link start + route start ≤ bound ↔ ∃ a ∈ edges, link a + route a ≤ bound := by
  constructor
  · exact fun h => ⟨start, mem, h⟩
  · rintro ⟨a, ha, h⟩
    exact Nat.le_trans (best a ha) h

variable {K : Type} [Lean.Grind.CommRing K]

-- Remove the squared distance to the nearest observation. Common
-- exponential factors in numerator and denominator cancel.
theorem gaussian_gap (d near : K) :
    (d - near) * (d + near) = d*d - near*near := by
  grind

theorem common_weight (a total factor inv shifted : K)
    (h : total * inv = 1) (h' : factor * total * shifted = 1) :
    factor * a * shifted = a * inv := by
  grind

theorem joint_mass (n forward reverse scale : K) (a : forward = n)
    (b : reverse = n) (h : (2 * n) * scale = 1) :
    (forward + reverse) * scale = 1 := by
  grind

-- A strict triangle stores just one copy of each Student numerator.
theorem double_triangle (weights : List K) :
    (weights.map (fun x => x + x)).sum = 2 * weights.sum := by
  induction weights with
  | nil => simp; grind
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem opposite_forces (x y p q w : K) :
    4 * (p - q) * w * (x - y) + 4 * (p - q) * w * (y - x) = 0 := by
  grind

theorem translation_invariant (x y center : K) :
    ((x - center) - (y - center))^2 = (x - y)^2 := by
  grind

-- The hypothesis is the whole state, including the iteration, gains,
-- velocity and the fixed schedule. Restarting from positions alone
-- does not satisfy it.
def updates {S : Type} (step : S → S) (s : S) : Nat → S
  | 0 => s
  | k + 1 => step (updates step s k)

theorem continue_updates {S : Type} (step : S → S) (s : S) (a b : Nat) :
    updates step s (a + b) = updates step (updates step s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

-- Directed fuzzy memberships are combined before drawing samples.
def unionWeight (p q : K) := p + q - p*q

theorem complement_union (p q : K) :
    1 - unionWeight p q = (1-p)*(1-q) := by
  unfold unionWeight
  grind

def mixedWeight (p q t : K) := t * unionWeight p q + (1-t) * p*q

theorem mixed_symmetric (p q t : K) :
    mixedWeight p q t = mixedWeight q p t := by
  unfold mixedWeight unionWeight
  grind

theorem one_way (p t : K) :
    mixedWeight p 0 t = t*p := by
  unfold mixedWeight unionWeight
  grind

theorem reciprocal_curve (odds q : K) (h : (1 + odds) * q = 1) :
    odds * q = 1 - q := by
  grind

-- With two moving endpoints, the attractive update preserves the
-- center even after clipping a coordinate's step.
theorem pair_center (x y delta : K) : (x+delta) + (y-delta) = x+y := by
  grind

-- A normalized weighted average of training positions is equivariant
-- under translations. The sums here may cover any number of neighbors.
theorem transport (weighted total inv shift : K) (h : total * inv = 1) :
    (weighted + shift * total) * inv = weighted*inv + shift := by
  grind

-- On a normalized graph, the shift keeps the eigenvectors and
-- reverses the order of the normalized Laplacian eigenvalues.
theorem shifted_axis (x ax lambda : K) (axis : x - ax = lambda * x) :
    2*x + ax = (3 - lambda) * x := by
  grind

theorem spectral_residual (x ax lambda : K) :
    2*x + ax - (3-lambda)*x = -((x-ax) - lambda*x) := by
  grind

-- On the vector of square roots of the degrees the neighbor factor
-- cancels on each edge. Summing the row leaves the degree.
theorem normalized_edge (w u v inv : K) (hv : inv*v = 1) :
    w*u*inv*v = w*u := by
  grind

theorem fixed_mode (degree r inv : K) (hr : r*r = degree) (hi : inv*r = 1) :
    2*r + inv*degree = 3*r := by
  grind

-- The component along a fixed unit vector after projection. A power
-- step of a symmetric operator preserves orthogonality to an eigenmode.
theorem remove_component (dot norm : K) (unit : norm = 1) :
    dot - dot*norm = 0 := by
  grind

theorem fixed_orthogonal (dot next : K) (perp : dot = 0) (step : next = 3*dot) :
    next = 0 := by
  grind

-- A compressed quadtree has no unary nodes. A leaf may represent
-- several coincident points, so the number of leaves is at most n.
theorem cell_capacity (n inner leaves : Nat) (nonempty : 0 < leaves)
    (occupied : leaves ≤ n) (branches : 2*inner ≤ inner + leaves - 1) :
    inner + leaves ≤ 2*n - 1 := by
  omega

theorem self_exclusion (lo i hi : Nat) (hl : lo ≤ i) (hr : i < hi) :
    (i - lo) + (hi - (i+1)) = hi - lo - 1 := by
  omega

-- Replacing two coincident leaves with their combined multiplicity
-- changes neither normalization nor repulsion in exact arithmetic.
theorem pooled_force (a b weight delta : K) :
    ((a + b)*weight, (a+b)*weight*weight*delta) =
      (a*weight+b*weight, a*weight*weight*delta + b*weight*weight*delta) := by
  apply Prod.ext <;> simp only <;> grind

theorem force_decomposition (p weight inv delta strength : K) :
    4*(strength*p - weight*inv)*weight*delta =
      4*(strength*p*weight*delta - (weight*weight*delta)*inv) := by
  grind

-- Scalar moments of centered displacements. A common translation
-- adds only its squared length when the weighted mean is zero.
def translateCost (rs : List (K × K)) (t : K) : K :=
  (rs.map (fun (w,r) => w * ((r + t) * (r + t)))).sum

theorem centered_translation (rs : List (K × K)) (t : K)
    (mean : (rs.map (fun (w,r) => w*r)).sum = 0) :
    translateCost rs t = translateCost rs 0 + (rs.map Prod.fst).sum * (t*t) := by
  have aux (xs : List (K × K)) :
      translateCost xs t = translateCost xs 0 + (xs.map Prod.fst).sum * (t*t)
        + 2 * (xs.map (fun (w,r) => w*r)).sum * t := by
    induction xs with
    | nil => simp [translateCost]; grind
    | cons x xs ih =>
      rcases x with ⟨w,r⟩
      simp [translateCost] at ih ⊢
      grind
  have h := aux rs
  rw [mean] at h
  grind

-- For a fixed orthogonal map the two quadratic moments are fixed.
-- Only the cross term depends on the choice of orientation.
def alignCost (a b c s : K) : K := b - 2*s*c + s*s*a

theorem alignment_scale (a b c s delta : K) (hu : s * a = c) :
    alignCost a b c (s+delta) = alignCost a b c s + a*delta*delta := by
  unfold alignCost
  grind

theorem alignment_orientation (a b c gain s : K) :
    alignCost a b (c + gain) s = alignCost a b c s - 2*s*gain := by
  unfold alignCost
  grind

theorem unit_disparity (c : K) :
    alignCost 1 1 c c = (1-c)*(1+c) := by
  unfold alignCost
  grind

theorem permutation_count (b hits : Nat) (h : hits ≤ b) :
    0 < hits+1 ∧ hits+1 ≤ b+1 := by
  omega

end Yulang.BiocManifold
