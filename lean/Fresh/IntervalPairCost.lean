import Fresh.IntervalPairSolver

/-! Charge every pop, including duplicates. Each expansion inspects
    at most all previously seen facts plus itself, in both orders. -/
namespace Fresh.Interval.Rigid.Pair

private theorem one (v a) : (unary v a).length ≤ 2 := by
  cases a with
  | le x y =>
    cases x <;> cases y <;> simp [unary,children]
    split <;> simp
  | joint x y =>
    cases x <;> cases y <;> simp [unary,descend,lock]
    split <;> simp

private theorem two (a b) : (combine a b).length ≤ 2 := by
  cases a <;> cases b <;> simp [combine] <;> split <;> simp <;> split <;> simp

theorem fire_bound (v seen a) :
    (fire v seen a).length ≤ 2 + 4 * (seen.length + 1) := by
  have bound (xs : List Fact) :
      (xs.flatMap fun b => combine a b ++ combine b a).length ≤ 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_append,List.length_cons,Nat.mul_succ]
      have := two a b
      have := two b a
      omega
  rw [fire,List.length_append]
  exact Nat.add_le_add (one _ _) (bound _)

theorem run_bound (v k seen todo) :
    (run v k seen todo).pops ≤ todo.length + k * (2 + 4 * (seen.length + k)) := by
  cases todo with
  | nil => rw [run.eq_def]; simp
  | cons a todo =>
    rw [run.eq_def]
    dsimp only
    split
    · have := run_bound v k seen todo
      simp only [tick,List.length_cons]
      omega
    cases k with
    | zero => simp
    | succ k =>
      have tail := run_bound v k (a::seen) (fire v seen a ++ todo)
      rw [List.length_cons,List.length_append,show seen.length+1+k = seen.length+(k+1) by omega] at tail
      have := fire_bound v seen a
      simp only [tick,List.length_cons]
      rw [Nat.succ_mul k]
      omega
termination_by (k,todo.length)

theorem compute_bound (v cs) :
    let n := (nodes cs).length
    let m := 2 * n * n
    (compute v cs).facts.length ≤ m ∧
    (compute v cs).pops ≤ cs.length + n * 2 + m * (2 + 4 * m) := by
  refine ⟨cap (complete v cs).1 (computed (inside v cs)),?_⟩
  have len : (seeds cs).length = cs.length + (nodes cs).length * 2 := by
    simp only [seeds,List.length_append,List.length_map,List.length_flatMap,List.length_cons,
      List.length_nil,List.map_const',List.sum_replicate_nat]
  simpa only [compute,len,limit,List.length_nil,Nat.zero_add] using
    run_bound v (limit cs) [] (seeds cs)

end Fresh.Interval.Rigid.Pair
