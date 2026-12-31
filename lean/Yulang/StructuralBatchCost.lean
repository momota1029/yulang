import Yulang.StructuralBatchStep

/-! # Across both recursive calls every structural head is exposed at most once -/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "J" => Job d K

/-- Number of invocations of frontAcc, including dropped heads. -/
def exposed (pol : Bool) : T → Nat
  | .union x y => if pol then 1 + exposed pol x + exposed pol y else 1
  | .inter x y => if pol then 1 else 1 + exposed pol x + exposed pol y
  | _ => 1

def visits (pol : Bool) (ts : List T) := (ts.map (exposed pol)).sum

private theorem accounting (pol : Bool) (t : T) (ts : List T) :
    exposed pol t + weight (frontAcc pol t ts) + ts.length =
      nodes t + weight ts + (frontAcc pol t ts).length := by
  induction t generalizing ts with
  | union x y l r | inter x y l r =>
    have hl := l (frontAcc pol y ts)
    have hr := r ts
    cases pol <;> simp only [exposed, frontAcc, nodes, weight_cons, List.length_cons,
      ite_true, Bool.false_eq_true, ite_false] <;> omega
  | _ => cases pol <;> simp only [exposed, frontAcc, nodes, weight_cons, List.length_cons] <;> omega

theorem visits_exact (pol : Bool) (ts : List T) :
    visits pol ts + weight (front pol ts) = weight ts + (front pol ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := accounting pol t (front pol ts)
    change exposed pol t + visits pol ts + weight (frontAcc pol t (front pol ts)) =
      weight (t :: ts) + (frontAcc pol t (front pol ts)).length
    rw [weight_cons]
    omega

private theorem nonzero (pol : Bool) (ts : List T) (h : front pol ts ≠ []) :
    0 < visits pol ts := by
  cases ts with
  | nil => exact False.elim (h rfl)
  | cons t ts =>
    have : 0 < exposed pol t := by
      cases t <;> cases pol <;> simp [exposed] <;> omega
    change 0 < exposed pol t + visits pol ts
    omega

def Job.visits (j : J) := Batch.visits true j.left + Batch.visits false j.right

variable [DecidableEq K]

private theorem spent (a b : Shape d K) :
    (splitHeads a b).children + a.unpack.length + b.unpack.length ≤
      weight a.unpack + weight b.unpack := by
  have ha := length_le_weight a.unpack
  have hb := length_le_weight b.unpack
  rw [splitHeads.eq_def]
  split
  · simpa only [Step.children, Nat.zero_add] using Nat.add_le_add ha hb
  · rw [pair_weight, pair_weight]
    simp only [Step.children, Job.size, Shape.unpack, List.length_map]
    omega
  · split
    · rw [tag_weight, tag_weight]
      simp only [Step.children, Job.size, Shape.unpack, List.length_map]
      omega
    · simpa only [Step.children, Nat.zero_add] using Nat.add_le_add ha hb
  · split
    · rw [arrow_weight, arrow_weight]
      simp only [Step.children, Job.size, Shape.unpack, List.length_map]
      omega
    · simpa only [Step.children, Nat.zero_add] using Nat.add_le_add ha hb
  · simpa only [Step.children, Nat.zero_add] using Nat.add_le_add ha hb

theorem step_cost (j : J) :
    j.visits + (step j).children ≤ j.size := by
  have l := visits_exact true j.left
  have r := visits_exact false j.right
  have ll := length_le_weight (front true j.left)
  have rr := length_le_weight (front false j.right)
  unfold step Job.size Job.visits
  dsimp only
  split
  · rw [Step.children]; omega
  · rw [settle_children]
    unfold inspect
    split
    · rename_i a b ha hb
      have h := spent a b
      rw [shape_exact ha, shape_exact hb] at h
      omega
    · rw [Step.children]; omega

theorem step_progress (j : J) {s : Step d K} (e : step j = s)
    (next : ∀ b, s ≠ .stop b) : s.children < j.size := by
  have p : 0 < j.visits := by
    unfold step at e
    dsimp only at e
    split at e
    · exact False.elim (next _ e.symm)
    · rename_i ne
      simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at ne
      exact Nat.add_pos_left (nonzero _ _ ne.1) _
  have paid := step_cost j
  rw [e] at paid
  omega

end Yulang.StructuralDecisions.Batch
