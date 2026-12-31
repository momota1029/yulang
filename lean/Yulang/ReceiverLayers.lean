import Std

/-!
# Ordered waves of receiver demands with direct producers

A producer is an earlier method result after zero or more written
applications. Several sites can demand the same result. The expansion
of the graph, including fresh names, may depend on the entire order.
-/
namespace Yulang.UnifiedInference.ReceiverLayers

variable {S M G : Type}

/-- A finite plan ranks every site. A dependency points to a site one
wave earlier. The supplier of a root was chosen before this plan. -/
structure Plan (S M : Type) where
  parent : S → Option S
  rank : S → Nat
  choice : S → M
  step : ∀ x, rank x = ((parent x).map (fun y => rank y + 1)).getD 0

variable (p : Plan S M) (add : G → S × M → G) (resolve : G → S → Option M)

def layer (n : Nat) (xs : List S) :=
  (xs.filter fun x => p.rank x == n).map fun x => (x, p.choice x)

def pending (n : Nat) (xs : List S) :=
  xs.filter fun x => decide (n ≤ p.rank x)

def run : Nat → Nat → G → List S → G
  | 0, _, g, _ => g
  | k + 1, n, g, xs => run k (n + 1) ((layer p n xs).foldl add g) xs

/-- Every pending site reads one common graph before the wave commits. -/
def scan : Nat → G → List S → G × List S
  | 0, g, xs => (g, xs)
  | k + 1, g, xs =>
    let ready := xs.filterMap fun x => (resolve g x).map (x, ·)
    let rest := xs.filter fun x => (resolve g x).isNone
    scan k (ready.foldl add g) rest

/-- Readiness is determined by the parent alone. A stable method has
priority whenever the parent is present. Installing this layer extends
the valid states of the ordinary resolver. -/
structure Valid (xs : List S) (ok : G → Prop) (seen : G → S → Prop) : Prop where
  closed : ∀ x ∈ xs, ∀ y, p.parent x = some y → y ∈ xs
  ready : ∀ g, ok g → ∀ x ∈ xs, ¬seen g x →
    (∀ y, p.parent x = some y → seen g y) → resolve g x = some (p.choice x)
  blocked : ∀ g, ok g → ∀ x ∈ xs, ¬seen g x →
    ∀ y, p.parent x = some y → ¬seen g y → resolve g x = none
  extend : ∀ g n, ok g → (∀ x ∈ xs, seen g x ↔ p.rank x < n) →
    let next := (layer p n xs).foldl add g
    ok next ∧ ∀ x ∈ xs, (seen next x ↔ seen g x ∨ p.rank x = n)

variable {p add resolve} {xs : List S} {ok : G → Prop} {seen : G → S → Prop}

private theorem next_answer (v : Valid p add resolve xs ok seen) {g : G} {n : Nat}
    (good : ok g) (done : ∀ x ∈ xs, seen g x ↔ p.rank x < n)
    (x : S) (hx : x ∈ xs) (h : n ≤ p.rank x) :
    resolve g x = if p.rank x == n then some (p.choice x) else none := by
  have fresh := mt (done x hx).mp (Nat.not_lt.mpr h)
  have step := p.step x
  split
  · rename_i e
    have eq := beq_iff_eq.mp e
    apply v.ready g good x hx fresh
    intro y hy
    apply (done y (v.closed x hx y hy)).mpr
    simp [hy] at step
    omega
  · rename_i e
    have ne : p.rank x ≠ n := fun a => e (beq_iff_eq.mpr a)
    cases hy : p.parent x with
    | none => simp [hy] at step; omega
    | some y =>
      apply v.blocked g good x hx fresh y hy
      simp [hy] at step
      rw [done y (v.closed x hx y hy)]
      omega

private theorem partition (p : Plan S M) (f : S → Option M) (n : Nat) (xs : List S)
    (answer : ∀ x ∈ xs, n ≤ p.rank x →
      f x = if p.rank x == n then some (p.choice x) else none) :
    ((pending p n xs).filterMap fun x => (f x).map (x, ·)) = layer p n xs ∧
    ((pending p n xs).filter fun x => (f x).isNone) = pending p (n + 1) xs := by
  unfold pending layer
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, b⟩ := ih (fun y mem => answer y (.tail _ mem))
    by_cases h : n ≤ p.rank x
    · have e := answer x (.head _) h
      by_cases eq : p.rank x = n
      · simp [eq] at e
        simp [eq, e, a, b]
      · have gt : n + 1 ≤ p.rank x := by omega
        simp [eq] at e
        simp [h, gt, eq, e, a, b]
    · have lt : ¬n + 1 ≤ p.rank x := by omega
      have ne : p.rank x ≠ n := by omega
      simp [h, lt, ne, a, b]

theorem layers (v : Valid p add resolve xs ok seen) (k n : Nat) (g : G)
    (good : ok g) (done : ∀ x ∈ xs, seen g x ↔ p.rank x < n) :
    scan add resolve k g (pending p n xs) =
      (run p add k n g xs, pending p (n + k) xs) := by
  induction k generalizing g n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, b⟩ := partition p (resolve g) n xs (next_answer v good done)
    obtain ⟨valid, more⟩ := v.extend g n good done
    rw [scan, a, b, run, ih _ _ valid]
    · rw [show n + 1 + k = n + (k + 1) by omega]
    · intro x hx
      rw [more x hx, done x hx]
      omega

/-- Stable order within a layer matters for fresh ports and diagnostics. -/
theorem exact_run (v : Valid p add resolve xs ok seen) (k : Nat) (g : G)
    (good : ok g) (fresh : ∀ x ∈ xs, ¬seen g x) (height : ∀ x ∈ xs, p.rank x < k) :
    scan add resolve k g xs = (run p add k 0 g xs, []) := by
  have eq := layers v k 0 g good (by simpa using fresh)
  have none : pending p k xs = [] := by
    simp only [pending, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro x hx
    exact Nat.not_le.mpr (height x hx)
  have all : pending p 0 xs = xs := List.filter_eq_self.mpr (by simp)
  rwa [all, Nat.zero_add, none] at eq

end Yulang.UnifiedInference.ReceiverLayers
