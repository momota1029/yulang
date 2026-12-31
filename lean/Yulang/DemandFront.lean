import Std

/-!
# Irredundant lists of demands

Read `le x y` as “checking x also discharges y”. The comparison may be
a preorder. For a *fixed* upward closed question, a smaller set could
suffice. Here one list must answer *every* such question exactly.

The list belongs to one context, including any shared assignments. This
does not decide whether two contexts or two evidence choices can be
identified. No effects, evaluation order or first error locations are
observed by a universal proposition on this list.
-/

namespace Yulang.DemandFront

variable {α : Type}

/-- Keep a previous representative on a tie. If no previous element covers
the new demand, add it and remove those that it covers. -/
def retain (le : α → α → Bool) (x : α) (ys : List α) : List α :=
  if ys.any (fun y => le y x) then ys
  else x :: ys.filter (fun y => !le x y)

/-- Keep one original representative per minimal equivalence class.
The right fold chooses the last representative in the input. -/
def prune (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (retain le) []

private theorem prune_cons (le : α → α → Bool) (x : α) (xs : List α) :
    prune le (x :: xs) = retain le x (prune le xs) := by
  simp only [prune, List.foldr_cons]

theorem sublist (le : α → α → Bool) (xs : List α) :
    (prune le xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons x xs ih =>
    rw [prune_cons, retain]
    split
    · exact ih.cons x
    · exact (List.filter_sublist.trans ih).cons_cons x

theorem length_le (le : α → α → Bool) (xs : List α) :
    (prune le xs).length ≤ xs.length :=
  (sublist le xs).length_le

theorem antichain (le : α → α → Bool) (xs : List α) :
    (prune le xs).Pairwise (fun x y => le x y = false ∧ le y x = false) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [prune_cons, retain]
    split
    · exact ih
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_, ih.filter _⟩
      intro y mem
      obtain ⟨old, test⟩ := List.mem_filter.mp mem
      exact ⟨(Bool.not_eq_true' _).mp test,
        Bool.eq_false_iff.mpr fun hit => h (List.any_eq_true.mpr ⟨y, old, hit⟩)⟩

/-- Every original demand has a retained demand below it. -/
theorem covered (le : α → α → Bool) (refl : ∀ x, le x x = true)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs : List α) : ∀ x ∈ xs, ∃ y ∈ prune le xs, le y x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [prune_cons, retain]
    split
    · rename_i h
      intro v mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact List.any_eq_true.mp h
      · exact ih v tail
    · intro v mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_, .head _, refl _⟩
      obtain ⟨y, old, yv⟩ := ih v tail
      cases h : le x y with
      | false => exact ⟨y, .tail _ (List.mem_filter.mpr ⟨old, (Bool.not_eq_true' _).mpr h⟩), yv⟩
      | true => exact ⟨x, .head _, trans h yv⟩

theorem all_iff (le : α → α → Bool) (refl : ∀ x, le x x = true)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs : List α) (R : α → Prop) (up : ∀ {x y}, R x → le x y = true → R y) :
    (∀ x ∈ prune le xs, R x) ↔ (∀ x ∈ xs, R x) := by
  constructor
  · intro hp x mem
    obtain ⟨y, retained, yx⟩ := covered le refl trans xs x mem
    exact up (hp y retained) yx
  · exact fun h x mem => h x ((sublist le xs).subset mem)

private theorem comparable_eq (le : α → α → Bool) {xs : List α}
    (sep : xs.Pairwise (fun x y => le x y = false ∧ le y x = false))
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (xy : le x y = true) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hx with rfl | mx <;>
      rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact False.elim (Bool.eq_false_iff.mp (head _ my).1 xy)
    · exact False.elim (Bool.eq_false_iff.mp (head _ mx).2 xy)
    · exact ih tail mx my

/-- A retained demand cannot be replaced by a family of inequivalent
demands, even if those demands were absent from the original list. -/
theorem representative (le : α → α → Bool) (refl : ∀ x, le x x = true)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs ys : List α)
    (same : ∀ R : α → Prop, (∀ {x y}, R x → le x y = true → R y) →
      ((∀ x ∈ ys, R x) ↔ (∀ x ∈ xs, R x))) :
    ∀ x ∈ prune le xs, ∃ y ∈ ys, le x y = true ∧ le y x = true := by
  let upper (zs : List α) (x : α) := ∃ z ∈ zs, le z x = true
  have up (zs : List α) {x y : α} (mem : upper zs x) (xy : le x y = true) :
      upper zs y := by
    obtain ⟨z, hz, zx⟩ := mem
    exact ⟨z, hz, trans zx xy⟩
  intro x hx
  obtain ⟨y, hy, yx⟩ := (same (upper ys) (up ys)).mp
    (fun a ha => ⟨a, ha, refl a⟩) x ((sublist le xs).subset hx)
  obtain ⟨z, hz, zy⟩ := (same (upper (prune le xs)) (up _)).mpr
    (covered le refl trans xs) y hy
  have eq := comparable_eq le (antichain le xs) hz hx (trans zy yx)
  exact ⟨y, hy, eq ▸ zy, yx⟩

private theorem count_representatives (le : α → α → Bool)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs ys : List α)
    (sep : xs.Pairwise (fun x y => le x y = false ∧ le y x = false))
    (hits : ∀ x ∈ xs, ∃ y ∈ ys, le x y = true ∧ le y x = true) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨y, mem, xy, _⟩ := hits x (.head _)
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp mem
    have rest : xs.length ≤ (l ++ r).length := by
      apply ih _ tail
      intro z hz
      obtain ⟨w, hw, zw, wz⟩ := hits z (.tail _ hz)
      refine ⟨w, List.mem_append.mpr ?_, zw, wz⟩
      rcases List.mem_append.mp hw with left | right
      · exact .inl left
      rcases List.mem_cons.mp right with rfl | hr
      · exact False.elim (Bool.eq_false_iff.mp (head z hz).1 (trans xy wz))
      · exact .inr hr
    simp only [List.length_cons, List.length_append] at rest ⊢
    omega

/-- Cardinality optimality, quantified over all lists, not just sublists.
No decidable equality on demands or antisymmetry of comparison is needed. -/
theorem minimal (le : α → α → Bool) (refl : ∀ x, le x x = true)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs ys : List α)
    (same : ∀ R : α → Prop, (∀ {x y}, R x → le x y = true → R y) →
      ((∀ x ∈ ys, R x) ↔ (∀ x ∈ xs, R x))) :
    (prune le xs).length ≤ ys.length :=
  count_representatives le trans _ _ (antichain le xs)
    (representative le refl trans xs ys same)

/-- Independently reduced parts may be merged and reduced again. The
question and its shared context are the same in both parts. -/
theorem merge_iff (le : α → α → Bool) (refl : ∀ x, le x x = true)
    (trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (xs ys : List α) (R : α → Prop) (up : ∀ {x y}, R x → le x y = true → R y) :
    (∀ x ∈ prune le (prune le xs ++ prune le ys), R x) ↔ (∀ x ∈ xs ++ ys, R x) := by
  rw [all_iff le refl trans _ R up, List.forall_mem_append, List.forall_mem_append,
    all_iff le refl trans xs R up, all_iff le refl trans ys R up]

theorem prune_of_antichain (le : α → α → Bool) (xs : List α)
    (sep : xs.Pairwise (fun x y => le x y = false ∧ le y x = false)) :
    prune le xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    have test : xs.any (fun y => le y x) = false :=
      List.any_eq_false.mpr fun y hy => Bool.eq_false_iff.mp (head y hy).2
    have keep : xs.filter (fun y => !le x y) = xs :=
      List.filter_eq_self.mpr fun y hy => (Bool.not_eq_true' _).mpr (head y hy).1
    rw [prune_cons, ih tail, retain, test, keep]
    rfl

theorem idempotent (le : α → α → Bool) (xs : List α) :
    prune le (prune le xs) = prune le xs :=
  prune_of_antichain le _ (antichain le xs)

/-- Charge two full scans of comparisons per insertion, one for `any`
and one for `filter`. This overcharges early exits. It is a cost model
of the fold, not an extra computation performed by `prune`. -/
def scanBudget (le : α → α → Bool) : List α → Nat
  | [] => 0
  | _ :: xs => scanBudget le xs + 2 * (prune le xs).length

/-- A bound on all antichains drawn from this input suffices. The length
of the final result alone would not bound the intervening lists. -/
theorem scanBudget_le (le : α → α → Bool) (xs : List α) (w : Nat)
    (width : ∀ ys : List α, ys.Sublist xs →
      ys.Pairwise (fun x y => le x y = false ∧ le y x = false) → ys.length ≤ w) :
    scanBudget le xs ≤ 2 * w * xs.length := by
  induction xs with
  | nil => simp [scanBudget]
  | cons x xs ih =>
    have bound := (List.sublist_cons_self x xs)
    have old := ih (fun ys sub => width ys (sub.trans bound))
    have next := width _ ((sublist le xs).trans bound) (antichain le xs)
    rw [scanBudget, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add old (Nat.mul_le_mul_left _ next)

namespace Examples

/-- Compare just the first coordinate. The second identifies the original
occurrence. Only the last input of least first coordinate survives. -/
theorem equivalent_sites :
    prune (fun a b : Nat × Nat => decide (a.1 ≤ b.1))
      [(4, 0), (2, 1), (4, 2), (2, 3), (5, 4)] = [(2, 3)] := by
  decide

/-- A product order may retain more than one incomparable demand. -/
theorem two_coordinates :
    prune (fun a b : Nat × Nat => decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2))
      [(1, 1), (0, 1), (1, 0), (2, 2)] = [(0, 1), (1, 0)] := by
  decide

end Examples

end Yulang.DemandFront
