import Yulang.RegisterCalls

/-! The active marks either do not exist or already consist of one
consecutive run on each side of the handler. Each operation permits
the next one under the same grant. Neither its arguments nor its
result need transport. Model only the repeated boundary accounting. -/
namespace InductionEntry
open Yulang.RegisterCalls

structure Spine where
  last : Nat
  size : Nat
  caller : Nat
  resume : Nat
  boundaries : Nat
  crossings : Nat
  allowed : Nat

def grow (s : Spine) (n : Nat) : Spine :=
  ⟨s.last+n, s.size+n, s.caller+n, s.resume+n,
   s.boundaries+n*2, s.crossings+n, s.allowed+n⟩

def repeatStep (s : Spine) : Nat → Spine
  | 0 => s
  | n+1 => grow (repeatStep s n) 1

theorem together (s : Spine) (n : Nat) : repeatStep s n = grow s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatStep, ih]
    simp [grow, Nat.succ_mul, Nat.add_assoc]

theorem accessible (s : Spine) (n : Nat) :
    (grow s n).allowed = (grow s n).crossings ↔ s.allowed = s.crossings := by
  simp [grow]

-- The resume frame unwinds the inner guards first. The caller still
-- has to leave the complete outer activation interval afterwards.
theorem balanced (s : Spine) (n first : Nat)
    (h : first+s.size = s.last+1) (inner : s.resume = s.size)
    (enough : s.resume ≤ s.boundaries) :
    first+(grow s n).size = (grow s n).last+1 ∧
    (grow s n).resume = (grow s n).size ∧
    (grow s n).boundaries - (grow s n).resume = s.boundaries - s.resume + n := by
  simp only [grow]
  omega

#print axioms together
#print axioms accessible
#print axioms balanced
#print axioms Yulang.RegisterCalls.merge_guards
#print axioms Yulang.RegisterCalls.merge_activations
end InductionEntry
