import Std

/-!
Each component has two fixed work costs in the same units, excluding
nested components. Components do not overlap each other. Other work is
unchanged. The bound assumes each phase still takes at least its stated
cost. It gives no evidence that the phases are independent or that any
particular implementation can realize the overlap.
-/
namespace Yuami.Overlap

structure Component where
  w : Nat
  s : Nat
  elapsed : Nat

def serial (c : Component) := c.w + c.s
def floorTime (c : Component) := max c.w c.s
def overlap (c : Component) := min c.w c.s

def total (cost : Component → Nat) : List Component → Nat
  | [] => 0
  | c :: cs => cost c + total cost cs

theorem split_cost (c : Component) : serial c = floorTime c + overlap c := by
  unfold serial floorTime overlap
  rcases Nat.le_total c.w c.s with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.add_comm]
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]

/-- Sum actual elapsed times before subtracting. A slow component can
therefore offset a faster one. Natural subtraction clips a net loss to zero. -/
theorem sum_bound (gain : Component → Nat) (cs : List Component)
    (bound : ∀ c ∈ cs, serial c ≤ c.elapsed + gain c) :
    total serial cs - total Component.elapsed cs ≤ total gain cs := by
  apply Nat.sub_le_iff_le_add'.mpr
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have head := bound c List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    rw [total, total, total, Nat.add_add_add_comm]
    exact Nat.add_le_add head tail

theorem overlap_bound (cs : List Component)
    (fixed : ∀ c ∈ cs, c.w ≤ c.elapsed ∧ c.s ≤ c.elapsed) :
    total serial cs - total Component.elapsed cs ≤ total overlap cs := by
  apply sum_bound
  intro c hc
  rw [split_cost]
  exact Nat.add_le_add_right (Nat.max_le.mpr (fixed c hc)) _

/-- A component can run serially or pay a non-overlapped coordination
cost. The positive part of the remaining overlap bounds its possible gain. -/
theorem coordination_bound (fee : Component → Nat) (cs : List Component)
    (schedule : ∀ c ∈ cs, serial c ≤ c.elapsed ∨ floorTime c + fee c ≤ c.elapsed) :
    total serial cs - total Component.elapsed cs ≤
      total (fun c => overlap c - fee c) cs := by
  apply sum_bound
  intro c hc
  rcases schedule c hc with h | h
  · exact Nat.le_add_right_of_le h
  · rw [split_cost]
    apply Nat.le_trans _ (Nat.add_le_add_right h _)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.sub_le_iff_le_add'.mp (Nat.le_refl _)) _

/-- Strict improvement under perfect overlap. The tie can stay serial. -/
theorem threshold (c : Component) (fee : Nat) :
    floorTime c + fee < serial c ↔ fee < overlap c := by
  rw [split_cost]
  exact Nat.add_lt_add_iff_left

#print axioms split_cost
#print axioms sum_bound
#print axioms overlap_bound
#print axioms coordination_bound
#print axioms threshold
end Yuami.Overlap
