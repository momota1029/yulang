import Yulang.ConstraintNormalForm

/-!
# Search clauses on demand

Visit conjuncts in the order of `normalise`, retaining only the current
clause at each level. A successful continuation preempts every remaining
alternative. A residual answer is provisional until the search exhausts
the remaining alternatives or finds a witness.
-/

namespace Yulang.OpenGraph.Search

open Inference ConstraintNormalForm

inductive Result (β : Type) where
  | found (x : β)
  | unsat
  | residual

variable {α β γ : Type}

private def next (first : Result β) (later : Unit → Result β) : Result β :=
  match first with
  | .found x => .found x
  | .unsat => later ()
  | .residual =>
    match later () with
    | .found x => .found x
    | _ => .residual

def visit {α : Type} (f : Formula α) (k : Clause α → Result β) : Result β :=
  match f with
  | .top => k .empty
  | .bot => .unsat
  | .tyLe l r => k (.singleton (.tyLe l r))
  | .rowLe l r => k (.singleton (.rowLe l r))
  | .existsSlot p => visit p fun a => k a.close
  | .or p q => next (visit p k) (fun _ => visit q k)
  | .and p q => visit p fun a => visit q fun b => k (a.combine b)

private theorem next_assoc (p q r : Result β) :
    next (next p (fun _ => q)) (fun _ => r) = next p (fun _ => next q (fun _ => r)) := by
  cases p <;> cases q <;> cases r <;> rfl

private def select (k : α → Result β) : List α → Result β
  | [] => .unsat
  | x :: xs => next (k x) (fun _ => select k xs)

private theorem select_single (k : α → Result β) (x : α) : select k [x] = k x := by
  rw [select]
  cases k x <;> rfl

private theorem select_map (k : γ → Result β) (f : α → γ) (xs : List α) :
    select k (xs.map f) = select (fun x => k (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, select, select, ih]

private theorem select_append (k : α → Result β) (xs ys : List α) :
    select k (xs ++ ys) = next (select k xs) (fun _ => select k ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, select, ih, select, next_assoc]

private theorem select_flatMap (k : γ → Result β) (f : α → List γ) (xs : List α) :
    select k (xs.flatMap f) = select (fun x => select k (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, select_append, ih, select]

private theorem visit_eq (f : Formula α) (k : Clause α → Result β) :
    visit f k = select k (normalise f) := by
  induction f with
  | bot => rfl
  | top | tyLe | rowLe => rw [visit, normalise, select_single]
  | existsSlot p ih => rw [visit, ih, normalise, select_map]
  | or p q l r => rw [visit, l, r, normalise, select_append]
  | and p q l r => simp only [visit, l, r, normalise, select_flatMap, select_map]

private theorem select_mem (k : α → Result β) (xs : List α) (y : Result β)
    (nonempty : y ≠ .unsat) (hit : select k xs = y) : ∃ x ∈ xs, k x = y := by
  induction xs with
  | nil => exact False.elim (nonempty hit.symm)
  | cons x xs ih =>
    rw [select] at hit
    have cases' : k x = y ∨ select k xs = y := by
      rw [← hit]
      cases k x <;> cases select k xs <;> simp [next]
    rcases cases' with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, eq⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

theorem visit_found (f : Formula α) (k : Clause α → Result β) (x : β)
    (hit : visit f k = .found x) : ∃ c ∈ normalise f, k c = .found x :=
  select_mem k _ _ (by intro h; cases h) ((visit_eq f k).symm.trans hit)

theorem visit_unsat (f : Formula α) (k : Clause α → Result β) :
    visit f k = .unsat ↔ ∀ c ∈ normalise f, k c = .unsat := by
  rw [visit_eq]
  induction normalise f with
  | nil => simp [select]
  | cons c cs ih =>
    rw [select, List.forall_mem_cons, ← ih]
    cases k c <;> cases select k cs <;> simp [next]

theorem visit_residual (f : Formula α) (k : Clause α → Result β)
    (hit : visit f k = .residual) : ∃ c ∈ normalise f, k c = .residual :=
  select_mem k _ _ (by intro h; cases h) ((visit_eq f k).symm.trans hit)

/-- Even a residual clause before the witness cannot hide that witness. -/
theorem visit_witness (f : Formula α) (k : Clause α → Result β) :
    (∃ x, visit f k = .found x) ↔ ∃ c ∈ normalise f, ∃ x, k c = .found x := by
  rw [visit_eq]
  induction normalise f with
  | nil => simp [select]
  | cons c cs ih =>
    simp only [select, List.mem_cons, or_and_right, exists_or, exists_eq_left, ← ih]
    cases k c <;> cases select k cs <;> simp [next]

end Yulang.OpenGraph.Search
