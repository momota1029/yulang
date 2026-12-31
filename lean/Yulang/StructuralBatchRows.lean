import Yulang.StructuralFocus

/-!
# Comparing families of signed rows

Keep a row of occurrences already accepted by every target. An equal
source needs just one equality check. Other sources send only their new
occurrences to the targets. The first nonempty row goes straight to the
targets, so even its first failure can stop the scan. No order or hash
on operation keys is required.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural

variable {d : Nat} {K : Type u} [DecidableEq K]
local notation "R" => Directed.Row d K

private def extra (x seen : R) : R :=
  if seen.isEmpty then x
  else if x = seen then []
  else x.filter fun o => decide (o ∉ seen)

private def checkAll (x : R) (ys : List R) : Bool :=
  x.isEmpty || ys.all (Focus.rowCheck x)

private def sweep (ys : List R) : List R → R → Bool
  | [], _ => true
  | x :: xs, seen =>
    let fresh := extra x seen
    checkAll fresh ys && sweep ys xs (fresh ++ seen)

def rows (xs ys : List R) : Bool :=
  match ys with
  | [] => true
  | [y] => xs.all fun x => Focus.rowCheck x y
  | _ => sweep ys xs []

private theorem extra_exact (x seen y : R) (prior : RowLe seen y) :
    RowLe (extra x seen) y ↔ RowLe x y := by
  unfold extra
  split
  · rfl
  split
  · rename_i eq
    subst x
    exact iff_of_true (row_bottom _) prior
  · constructor
    · intro fresh o mem
      by_cases old : o ∈ seen
      · exact prior o old
      · exact fresh o (List.mem_filter.mpr ⟨mem, decide_eq_true old⟩)
    · exact fun h o mem => h o (List.mem_filter.mp mem).1

private theorem checkAll_exact (x : R) (ys : List R) :
    checkAll x ys = true ↔ ∀ y ∈ ys, RowLe x y := by
  rw [checkAll, Bool.or_eq_true, List.all_eq_true]
  simp only [Focus.rowCheck_exact]
  apply or_iff_right_of_imp
  intro empty y _
  have := List.isEmpty_iff.mp empty
  subst x
  exact row_bottom y

private theorem sweep_exact (xs ys : List R) (seen : R) (prior : ∀ y ∈ ys, RowLe seen y) :
    sweep ys xs seen = true ↔ ∀ x ∈ xs, ∀ y ∈ ys, RowLe x y := by
  induction xs generalizing seen with
  | nil => simp [sweep]
  | cons x xs ih =>
    simp only [sweep, Bool.and_eq_true, checkAll_exact, List.forall_mem_cons]
    constructor
    · rintro ⟨fresh, tail⟩
      exact ⟨fun y hy => (extra_exact x seen y (prior y hy)).mp (fresh y hy),
        (ih _ (fun y hy => row_join_least (fresh y hy) (prior y hy))).mp tail⟩
    · rintro ⟨head, tail⟩
      have fresh := fun y hy => (extra_exact x seen y (prior y hy)).mpr (head y hy)
      exact ⟨fresh, (ih _ (fun y hy => row_join_least (fresh y hy) (prior y hy))).mpr tail⟩

theorem rows_exact (xs ys : List R) :
    rows xs ys = true ↔ ∀ a ∈ xs, ∀ b ∈ ys, RowLe a b := by
  match ys with
  | [] => simp [rows]
  | [y] => simp [rows, Focus.rowCheck_exact]
  | _ :: _ :: _ => exact sweep_exact xs _ [] (fun y _ => row_bottom y)

end Yulang.StructuralDecisions.Batch
