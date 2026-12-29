import Yulang.RegisterCalls

/-! Both arguments advance by a constant in the same direction. A leaf
returns its argument or a fixed integer. A join may fail, e.g. on an
overflow. These lemmas apply only to completed tables. -/
namespace IntegerSubproblems

variable (leaf : Int → Option Int) (join : Int → Int → Option Int)

inductive Value (a b : Int) : Int → Int → Prop where
  | done {x z} : leaf x = some z → Value a b x z
  | step {x l r z} : leaf x = none → Value a b (x+a) l → Value a b (x+b) r →
      join l r = some z → Value a b x z

-- The first shift and second shift are both multiples of step.
-- Entries beyond the last internal argument denote immediate leaves.
def point (x step : Int) (i : Nat) := x + i * step

theorem line (x step : Int) (a b height : Nat) (ha : 0 < a) (hb : 0 < b)
    (t : Nat → Int)
    (endpoints : ∀ i, height ≤ i → leaf (point x step i) = some (t i))
    (inside : ∀ i, i < height → leaf (point x step i) = none ∧
      join (t (i+a)) (t (i+b)) = some (t i)) :
    Value leaf join (a*step) (b*step) x (t 0) := by
  have visit (n i : Nat) (enough : height ≤ n+i) :
      Value leaf join (a*step) (b*step) (point x step i) (t i) := by
    induction n generalizing i with
    | zero => exact .done (endpoints i (by omega))
    | succ n ih =>
      by_cases h : i < height
      · have left := ih (i+a) (by omega)
        have right := ih (i+b) (by omega)
        simp only [point, Int.natCast_add, Int.add_mul, ← Int.add_assoc] at left right
        exact .step (inside i h).1 left right (inside i h).2
      · exact .done (endpoints i (by omega))
  simpa [point] using visit height 0 (by omega)

-- Otherwise level k and the count i of second edges determine the
-- argument. The two children are neighbors on the next level.
def atNode (x a b : Int) (k i : Nat) := x + k * a + i * (b-a)

theorem layers (x a b : Int) (height : Nat) (t : Nat → Nat → Int)
    (row : ∀ k i, k ≤ height → i ≤ k →
      leaf (atNode x a b k i) = some (t k i) ∨
      (k < height ∧ leaf (atNode x a b k i) = none ∧
        join (t (k+1) i) (t (k+1) (i+1)) = some (t k i))) :
    Value leaf join a b x (t 0 0) := by
  have visit (n k i : Nat) (eq : n+k = height) (hi : i ≤ k) :
      Value leaf join a b (atNode x a b k i) (t k i) := by
    induction n generalizing k i with
    | zero =>
      rcases row k i (by omega) hi with h | ⟨h, _⟩
      · exact .done h
      · omega
    | succ n ih =>
      rcases row k i (by omega) hi with h | ⟨_, miss, combine⟩
      · exact .done h
      · refine .step miss ?_ ?_ combine
        · rw [show atNode x a b k i + a = atNode x a b (k+1) i by
            simp only [atNode, Int.natCast_succ, Int.add_mul, Int.one_mul]
            omega]
          exact ih _ _ (by omega) (by omega)
        · rw [show atNode x a b k i + b = atNode x a b (k+1) (i+1) by
            simp only [atNode, Int.natCast_succ, Int.add_mul, Int.one_mul]
            omega]
          exact ih _ _ (by omega) (by omega)
  simpa [atNode] using visit height 0 0 (by omega) (by omega)

#print axioms line
#print axioms layers
end IntegerSubproblems
