import Std

/-! The checked predicate reads only the input. The scalar state
    is unchanged. A failed block publishes nothing and can be replayed. -/
namespace AllRows

variable {α σ : Type} (test : α → Bool) (want : Bool)

def run (state : σ) : List α → Option σ
  | [] => some state
  | x :: xs => if test x == want then run state xs else none

theorem firstFailure (state : σ) (xs : List α) :
    run test want state xs =
      if xs.any (fun x => test x != want) then none else some state := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run, ih, List.any_cons]
    by_cases h : test x = want <;> simp [h]

theorem append (state : σ) (xs ys : List α) :
    run test want state (xs ++ ys) =
      (run test want state xs).bind (fun s => run test want s ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run, ih]
    split <;> rfl

theorem replay (state : σ) (xs : List α) (redo : σ → σ)
    (hit : xs.any (fun x => test x != want)) :
    (run test want state xs).getD (redo state) = redo state := by
  simp [firstFailure, hit]

#print axioms firstFailure
#print axioms append
#print axioms replay
end AllRows
