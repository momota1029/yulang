import Std

namespace Fresh.Horn

structure Clause (α : Type) where
  head : α
  needs : List α

variable {α : Type}

def Closed (rs : List (Clause α)) (P : α → Prop) :=
  ∀ r ∈ rs, (∀ a ∈ r.needs, P a) → P r.head

variable [DecidableEq α]

def enabled (xs : List α) (r : Clause α) : Bool :=
  r.needs.all fun a => decide (a ∈ xs)

theorem enabled_iff (xs : List α) (r : Clause α) :
    enabled xs r = true ↔ ∀ a ∈ r.needs, a ∈ xs := by
  simp [enabled, List.all_eq_true]

private def dropHead (rs : List (Clause α)) (r : Clause α) :=
  rs.filter fun t => decide (t.head ≠ r.head)

/-- Positive finite inference. A firing removes all rules for its conclusion. -/
def close (rs : List (Clause α)) (xs : List α) : List α :=
  match _h : rs.find? (enabled xs) with
  | none => xs
  | some r => close (dropHead rs r) (r.head :: xs)
termination_by rs.length
decreasing_by
  unfold dropHead
  simp_wf
  exact ⟨r, List.mem_of_find?_eq_some _h, rfl⟩

theorem keep (rs : List (Clause α)) (xs : List α) : xs ⊆ close rs xs := by
  fun_induction close with
  | case1 => exact fun _ h => h
  | case2 _ _ _ _ ih => exact fun _ h => ih (List.mem_cons_of_mem _ h)

theorem closed (rs : List (Clause α)) (xs : List α) :
    Closed rs (· ∈ close rs xs) := by
  fun_induction close with
  | case1 rs xs h =>
    intro r mem ok
    exact False.elim (List.find?_eq_none.mp h r mem ((enabled_iff _ _).mpr ok))
  | case2 rs xs r _ ih =>
    intro t mem ok
    by_cases e : t.head = r.head
    · rw [e]; exact keep _ _ (by simp)
    · exact ih t (List.mem_filter.mpr ⟨mem, decide_eq_true e⟩) ok

theorem least {P : α → Prop} {rs : List (Clause α)} {xs : List α}
    (rules : Closed rs P) (base : ∀ a ∈ xs, P a) : ∀ a ∈ close rs xs, P a := by
  fun_induction close with
  | case1 => exact base
  | case2 rs xs r h ih =>
    apply ih
    · exact fun t mem => rules t (List.mem_filter.mp mem).1
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | hm
      · have ok := (enabled_iff _ _).mp (List.find?_some h)
        exact rules r (List.mem_of_find?_eq_some h) (fun b hb => base b (ok b hb))
      · exact base a hm

theorem origin {rs : List (Clause α)} {xs : List α} {a : α} (h : a ∈ close rs xs) :
    a ∈ xs ∨ ∃ r ∈ rs, r.head = a := by
  apply least (P := fun b => b ∈ xs ∨ ∃ r ∈ rs, r.head = b) _ _ a h
  · exact fun r mem _ => .inr ⟨r, mem, rfl⟩
  · exact fun _ m => .inl m

end Fresh.Horn
