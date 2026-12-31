import Yulang.DemandPolarCost

/-!
# An accepting family attaining the product order of growth

Each producer accepts any input and returns an integer under its own
tag. Each consumer supplies a Boolean under a distinct tag and accepts
any result. The arrows are pairwise incomparable on either side, so removing duplicate
or subsumed branches cannot reduce either family. All comparisons pass.
The count concerns the visits of this scan, excluding row and label costs.
-/

namespace Yulang.StructuralDecisions.Focus.Tight

open SignedStructural Demand.Interface.Dag

variable {d : Nat} {K : Type}
local notation "T" => Ty d K

def offer (i : Nat) : T := .arrow .top [] (.variant i (.base .int)) []

def demand (j : Nat) : T := .arrow (.variant j (.base .bool)) [] .top []

def source : Nat → T
  | 0 => offer 0
  | n + 1 => .union (source n) (offer (n + 1))

def target : Nat → T
  | 0 => demand 0
  | m + 1 => .inter (target m) (demand (m + 1))

theorem offer_le_iff (i j : Nat) : Subtype (offer i : T) (offer j) ↔ i = j := by
  constructor
  · intro h
    rw [offer, offer, arrow_forced] at h
    exact ((variant_forced _ _ _ _).mp h.2.2.2).1
  · rintro rfl
    exact .refl _

theorem demand_le_iff (i j : Nat) : Subtype (demand i : T) (demand j) ↔ i = j := by
  constructor
  · intro h
    rw [demand, demand, arrow_forced] at h
    exact ((variant_forced _ _ _ _).mp h.2.2.1).1.symm
  · rintro rfl
    exact .refl _

theorem accepts (n m : Nat) : Subtype (source n : T) (target m) := by
  have each (i : Nat) : Subtype (offer i : T) (target m) := by
    have one (j : Nat) : Subtype (offer i : T) (demand j) :=
      .arrow (.top _) (row_refl _) (.top _) (row_refl _)
    induction m with
    | zero => exact one 0
    | succ j ih => exact .interIntro ih (one (j + 1))
  induction n with
  | zero => exact each 0
  | succ i ih => exact .unionElim ih (each (i + 1))

theorem polar (n m : Nat) : Polar true (source n : T) ∧ Polar false (target m : T) := by
  constructor
  · induction n with
    | zero => exact ⟨trivial, trivial⟩
    | succ _ ih => exact ⟨rfl, ih, trivial, trivial⟩
  · induction m with
    | zero => exact ⟨trivial, trivial⟩
    | succ _ ih => exact ⟨rfl, ih, trivial, trivial⟩

theorem size (n m : Nat) :
    nodes (source n : T) = 5 * n + 4 ∧ nodes (target m : T) = 5 * m + 4 := by
  constructor
  · induction n <;> simp only [source, offer, nodes] <;> omega
  · induction m <;> simp only [target, demand, nodes] <;> omega

variable [DecidableEq K]

private theorem one (i j : Nat) :
    scan counted (offer i : T) (demand j) = ⟨true, 3, 0⟩ := by
  rw [scan.eq_def]
  simp only [offer, demand, StructuralBase.Ty.arrow.injEq, reduceCtorEq, false_and, ite_false]
  rw [scan.eq_def, scan.eq_def]
  rfl

private theorem scan_right (i m : Nat) :
    scan counted (offer i : T) (target (m + 1)) =
      counted.observe (counted.both (scan counted (offer i : T) (target m))
        (fun _ => scan counted (offer i : T) (demand (m + 1)))) := by
  rw [scan.eq_def]
  rfl

private theorem scan_left (n m : Nat) :
    scan counted (source (n + 1) : T) (target m) =
      counted.observe (counted.both (scan counted (source n : T) (target m))
        (fun _ => scan counted (offer (n + 1) : T) (target m))) := by
  cases m <;> rw [scan.eq_def] <;> rfl

private theorem one_offer (i m : Nat) :
    scan counted (offer i : T) (target m) = ⟨true, 4 * m + 3, 0⟩ := by
  induction m with
  | zero => exact one i 0
  | succ m ih =>
    rw [scan_right, ih, one]
    simp [Ops.observe, counted, Nat.mul_succ]

theorem scan_counted (n m : Nat) :
    scan counted (source n : T) (target m) =
      ⟨true, (n + 1) * (4 * m + 3) + n, 0⟩ := by
  induction n with
  | zero =>
    rw [source, one_offer, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  | succ n ih =>
    rw [scan_left, ih, one_offer]
    simp only [Ops.observe, counted, ite_true, Nat.zero_add, Nat.succ_mul]
    congr 1
    omega

/-- A constant fraction of the product upper bound is necessary for
this scan, even with just two base types and empty rows. -/
theorem tight (n m : Nat) :
    let a := (source n : T)
    let b := (target m : T)
    let result := scan counted a b
    result.answer = true ∧ result.searches = 0 ∧
      4 * (nodes a * nodes b) ≤ 25 * result.calls ∧ result.calls ≤ nodes a * nodes b := by
  have ⟨p, q⟩ := polar (d := d) (K := K) n m
  have ⟨sn, tm⟩ := size (d := d) (K := K) n m
  have product : (nodes (source n : T) + 1) * (nodes (target m : T) + 1) =
      25 * ((n + 1) * (m + 1)) := by
    rw [show nodes (source n : T) + 1 = 5 * (n + 1) by omega,
      show nodes (target m : T) + 1 = 5 * (m + 1) by omega, Nat.mul_mul_mul_comm]
  have calls : (scan counted (source n : T) (target m)).calls + 1 =
      4 * ((n + 1) * (m + 1)) := by
    rw [scan_counted, Nat.mul_left_comm, Nat.mul_succ]
    change (n + 1) * (4 * m + 3) + n + 1 = (n + 1) * (4 * m + 4)
    rw [Nat.mul_succ (n + 1) (4 * m + 3)]
    omega
  refine ⟨by rw [scan_counted], by rw [scan_counted], ?_, (scan_bound _ _ p q).1⟩
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at product
  omega

end Yulang.StructuralDecisions.Focus.Tight
