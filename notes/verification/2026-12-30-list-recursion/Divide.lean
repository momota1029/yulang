import Std

namespace Divide

variable {α : Type}

/-- Successful evaluations store the split point and use the call cost
    of each child. The two calls are siblings and release their budgets
    before the next call. -/
inductive Tree (limit divisor : Nat) (join : List α → List α → List α)
    (cutCost leftCost rightCost joinCost : Nat) :
    Nat → List α → List α → Prop where
  | leaf {fuel xs} (small : List.length xs < limit) :
      Tree limit divisor join cutCost leftCost rightCost joinCost fuel xs xs
  | node {fuel xs a b}
      (large : limit ≤ List.length xs)
      (cut : cutCost ≤ fuel) (finish : joinCost ≤ fuel)
      (lc : leftCost ≤ fuel) (rc : rightCost ≤ fuel)
      (left : Tree limit divisor join cutCost leftCost rightCost joinCost
        (fuel-leftCost) (xs.take (xs.length/divisor)) a)
      (right : Tree limit divisor join cutCost leftCost rightCost joinCost
        (fuel-rightCost) (xs.drop (xs.length/divisor)) b) :
      Tree limit divisor join cutCost leftCost rightCost joinCost fuel xs (join a b)

variable {limit divisor cut lc rc finish fuel : Nat}
variable {join : List α → List α → List α} {xs result : List α}

theorem agrees (ordinary : List α → List α)
    (stop : ∀ x, List.length x < limit → ordinary x = x)
    (step : ∀ x, limit ≤ List.length x →
        ordinary x = join (ordinary (x.take (x.length/divisor)))
                          (ordinary (x.drop (x.length/divisor))))
    (h : Tree limit divisor join cut lc rc finish fuel xs result) :
    ordinary xs = result := by
  induction h with
  | leaf small => exact stop _ small
  | node large _ _ _ _ _ _ ihl ihr => rw [step _ large, ihl, ihr]

theorem fits (bound : ∀ a b, (join a b).length ≤ a.length + b.length)
    (h : Tree limit divisor join cut lc rc finish fuel xs result) :
    result.length ≤ xs.length := by
  induction h with
  | leaf => exact Nat.le_refl _
  | @node _ ys a b _ _ _ _ _ _ _ ihl ihr =>
    apply Nat.le_trans (bound a b)
    have both := Nat.add_le_add ihl ihr
    simp only [List.length_take, List.length_drop] at both
    omega

theorem progress (n d : Nat) (two : 2 ≤ d) (large : d ≤ n) :
    0 < n/d ∧ n/d < n ∧ n - n/d < n := by
  have pos := Nat.div_pos large (by omega)
  have lt := Nat.div_lt_self (by omega : 0 < n) (by omega : 1 < d)
  omega

/-- The segment appended by the two children contains exactly the
    two results. Truncating to the previous length restores both
    ancestors' outstanding data and the order of the next write. -/
theorem buffers (pending out a b : List α) :
    let s := pending ++ a ++ b
    (s.take pending.length, (s.drop pending.length).take a.length,
     s.drop (pending.length+a.length), out ++ join a b) =
      (pending, a, b, out ++ join a b) := by
  dsimp
  rw [← List.drop_drop]
  simp [List.append_assoc]

#print axioms agrees
#print axioms fits
#print axioms progress
#print axioms buffers
end Divide
