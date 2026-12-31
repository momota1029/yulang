import Yulang.DemandSchedule

/-!
# Trading fewer comparisons for more residual checks

An antichain can have the full length of the input. Reserve two scans before
each insertion and charge only one if the demand was already covered.
Keep the unchecked prefix verbatim. Budget exhaustion never discards a demand.
-/

namespace Yulang.DemandFront

variable {α : Type}

structure Scan (α : Type) where
  kept : List α
  size : Nat
  charged : Nat

/-- The cached size avoids a full length traversal when insertion is skipped. -/
def scan (le : α → α → Bool) (limit : Nat) : List α → Scan α
  | [] => ⟨[], 0, 0⟩
  | x :: xs =>
    let r := scan le limit xs
    let cost := r.charged + 2 * r.size
    if cost ≤ limit then
      if r.kept.any (fun y => le y x) then
        ⟨r.kept, r.size, r.charged + r.size⟩
      else
        let ys := x :: r.kept.filter (fun y => !le x y)
        ⟨ys, ys.length, cost⟩
    else ⟨x :: r.kept, r.size + 1, r.charged⟩

theorem scan_bound (le : α → α → Bool) (limit : Nat) (xs : List α) :
    (scan le limit xs).charged ≤ limit ∧
    (scan le limit xs).size = (scan le limit xs).kept.length ∧
    (scan le limit xs).kept.Sublist xs := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨budget, size, sub⟩ := ih
    rw [scan]
    dsimp only
    split
    · rename_i enough
      split
      · exact ⟨by dsimp only; omega, size, sub.cons _⟩
      · exact ⟨enough, rfl, (List.filter_sublist.trans sub).cons_cons _⟩
    · exact ⟨budget, congrArg Nat.succ size, sub.cons_cons _⟩

private theorem retain_iff (le : α → α → Bool) (x : α) (ys : List α) (R : α → Prop)
    (up : ∀ {x y}, R x → le x y = true → R y) :
    (∀ y ∈ retain le x ys, R y) ↔ R x ∧ ∀ y ∈ ys, R y := by
  rw [retain]
  split
  · rename_i any
    obtain ⟨z, hz, zx⟩ := List.any_eq_true.mp any
    exact ⟨fun h => ⟨up (h z hz) zx, h⟩, And.right⟩
  · rw [List.forall_mem_cons]
    refine and_congr_right fun hx => ⟨?_, fun h y hy => h y (List.mem_filter.mp hy).1⟩
    intro h y hy
    cases test : le x y with
    | true => exact up hx test
    | false => exact h y (List.mem_filter.mpr ⟨hy, by simp [test]⟩)

theorem scan_exact (le : α → α → Bool) (limit : Nat) (xs : List α) (R : α → Prop)
    (up : ∀ {x y}, R x → le x y = true → R y) :
    (∀ y ∈ (scan le limit xs).kept, R y) ↔ ∀ y ∈ xs, R y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan, List.forall_mem_cons]
    dsimp only
    split
    · have h := (retain_iff le x (scan le limit xs).kept R up).trans (and_congr Iff.rfl ih)
      rw [retain] at h
      split <;> rename_i hit <;> simpa only [hit, Bool.false_eq_true, ite_true, ite_false] using h
    · rw [List.forall_mem_cons, ih]

/-- A budget covering the reference charge recovers the same representatives. -/
theorem scan_full (le : α → α → Bool) (limit : Nat) (xs : List α)
    (enough : scanBudget le xs ≤ limit) :
    (scan le limit xs).kept = prune le xs ∧ (scan le limit xs).charged ≤ scanBudget le xs := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    rw [scanBudget] at enough
    obtain ⟨prev, charge⟩ := ih (by omega)
    have size := (scan_bound le limit xs).2.1
    rw [scan]
    dsimp only
    rw [size, prev, ite_eq_left (by omega), scanBudget]
    change _ = retain le x (prune le xs) ∧ _
    rw [retain]
    split <;> exact ⟨rfl, by dsimp only; omega⟩

/-- The full scan charge grows quadratically on a pairwise incomparable input. -/
theorem scanBudget_wide (le : α → α → Bool) (xs : List α)
    (anti : xs.Pairwise (fun x y => le x y = false ∧ le y x = false)) :
    scanBudget le xs + xs.length = xs.length * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := (List.pairwise_cons.mp anti).2
    have prev := ih tail
    rw [scanBudget, prune_of_antichain _ _ tail, List.length_cons, Nat.mul_succ, Nat.succ_mul xs.length xs.length]
    omega

end Yulang.DemandFront

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact)

inductive Policy where
  | full
  | limited (perEntry : Nat)

variable {d : Nat} {K : Type} [DecidableEq K]
local notation "M" => model d K
local notation "T" => Ty d K
local notation "C" => Comp M

def Policy.select (mode : Policy) (ds : List C) : List T :=
  match mode with
  | .full => targets ds
  | .limited k =>
    let xs := requests ds
    (DemandFront.scan checkSigned (k * xs.length) xs).kept

theorem Policy.all (mode : Policy) (ds : List C) (R : T → Prop)
    (up : ∀ {x y}, R x → Subtype x y → R y) :
    (∀ t ∈ mode.select ds, R t) ↔ R .top ∧ ∀ p ∈ ds, R p.1 := by
  cases mode with
  | full => exact all_targets ds R up
  | limited k =>
    unfold select
    rw [DemandFront.scan_exact _ _ _ R (fun h le => up h ((checkSigned_exact ..).mp le))]
    exact requests_iff ds R up

theorem Policy.nonempty (mode : Policy) (ds : List C) : mode.select ds ≠ [] := by
  intro empty
  exact ((mode.all ds (fun _ => False) (fun h _ => h)).mp (by simp [empty])).1

end Yulang.Demand
