import Fresh.IntervalPairCost

/-! Count predicate calls in strip, charging even short-circuited
    searches for the entire child list. -/
namespace Fresh.Interval.Rigid.Pair

theorem tasks_size (s) : (tasks s).length = s.hi.length * (s.lo.length + 1) := by
  simp only [tasks,List.length_flatMap,List.length_cons,List.length_map,
    List.map_const',List.sum_replicate_nat]

theorem next_bound (v g t) : (next v g t).length ≤ 2 * (pool g).length := by
  have span (a) : (tasks (g.span a)).length ≤ (pool g).length := by
    rw [tasks_size,pool_size]
    exact Nat.mul_le_mul (List.length_filter_le _ _) (Nat.add_le_add_right (List.length_filter_le _ _) _)
  have step (b) : (tasks (g.step (fragment t) b)).length ≤ (pool g).length := by
    rw [tasks_size,pool_size]
    exact Nat.mul_le_mul (List.length_filter_le _ _) (Nat.add_le_add_right (List.length_filter_le _ _) _)
  unfold next
  split
  · split
    next a b _ _ => exact Nat.le_trans (span b) (by omega)
    · exact Nat.le_trans (step false) (by omega)
  · rw [List.length_append,Nat.two_mul]
    exact Nat.add_le_add (step _) (step _)
  · simp

def measured (v : Labels) (g : Graph) (xs : List Task) : List Task × Nat :=
  let ys := strip v g xs
  if _h : ys.length < xs.length then
    let r := measured v g ys
    (r.1,xs.length + r.2)
  else (xs,xs.length)
termination_by xs.length

theorem peel_bound (v g xs) :
    (measured v g xs).1 = peel v g xs ∧ (measured v g xs).2 ≤ xs.length * (xs.length+1) := by
  rw [measured,peel]
  split
  next lt =>
    obtain ⟨eq,small⟩ := peel_bound v g (strip v g xs)
    have h := Nat.le_trans small (Nat.mul_le_mul (Nat.le_of_lt lt) lt)
    rw [Nat.mul_succ]
    exact ⟨eq,by dsimp; omega⟩
  · rw [Nat.mul_succ]
    exact ⟨rfl,by dsimp; omega⟩
termination_by xs.length
decreasing_by assumption

theorem finite_iff (v g) : finiteCheck v g = true ↔
    ∀ x ∈ g.ns, ∀ t ∈ tasks (g.span x), ∃ h, Short v g h t := by
  constructor
  · exact fun ok x m t p => ⟨_,finite_sound ok x m t p⟩
  · intro ok
    simp only [finiteCheck,List.all_eq_true,decide_eq_true_eq]
    intro x m t p
    obtain ⟨_,short⟩ := ok x m t p
    exact removed short _

end Fresh.Interval.Rigid.Pair
