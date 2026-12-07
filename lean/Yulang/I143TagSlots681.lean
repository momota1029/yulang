import Yulang.I143AdaptiveTags681

/-! Normalize an authored finite list of variant slots under swaps
fixing a finite protected set. Each swap acts on the entire remaining
tuple, so duplicated slots are not made independent. -/
namespace Yulang.I143.C681.TagSlots

open AdaptiveTags (swap swap_left swap_else next below_next)

def normalize (S : List Nat) (k : Nat) : (xs : List Nat) → List Nat
  | [] => []
  | x :: xs =>
    if x ∈ S then x :: normalize S (k+1) xs
    else k :: normalize (k :: S) (k+1) (xs.map (swap x k))
termination_by xs => xs.length
decreasing_by all_goals simp

private theorem length_aux (n : Nat) (S : List Nat) (k : Nat) (xs : List Nat)
    (size : xs.length = n) : (normalize S k xs).length = xs.length := by
  induction n generalizing S k xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    subst xs
    rw [normalize]
  | succ n ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      have tail : xs.length = n := Nat.succ.inj size
      rw [normalize]
      by_cases h : x ∈ S
      · rw [ite_eq_left h]
        simp only [List.length_cons,ih S (k+1) xs tail]
      · rw [ite_eq_right h]
        have m : (xs.map (swap x k)).length = n := by simpa only [List.length_map] using tail
        simp only [List.length_cons,ih (k :: S) (k+1) _ m,List.length_map]

theorem length_eq (S : List Nat) (k : Nat) (xs : List Nat) :
    (normalize S k xs).length = xs.length :=
  length_aux xs.length S k xs rfl

def above (S : List Nat) (k : Nat) : Prop := ∀ i ∈ S, i < k

private theorem above_succ (S : List Nat) (k : Nat) (ok : above S k) :
    above S (k+1) := fun i member => Nat.lt_trans (ok i member) (Nat.lt_succ_self _)

private theorem above_push (S : List Nat) (k : Nat) (ok : above S k) :
    above (k :: S) (k+1) := by
  intro i member
  rcases List.mem_cons.mp member with rfl | h
  · exact Nat.lt_succ_self _
  · exact above_succ S k ok i h

/-- Bound the representative alphabet without assuming that a
fresh value did not already occur later in the original list. -/
private theorem range_aux (n : Nat) (S : List Nat) (k : Nat) (xs : List Nat)
    (size : xs.length = n) (ok : above S k) (i : Nat) (found : i ∈ normalize S k xs) :
    i ∈ S ∨ (k ≤ i ∧ i < k+xs.length) := by
  induction n generalizing S k xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    subst xs
    rw [normalize] at found
    cases found
  | succ n ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      have tail : xs.length = n := Nat.succ.inj size
      rw [normalize] at found
      by_cases name : x ∈ S
      · rw [ite_eq_left name] at found
        rcases List.mem_cons.mp found with rfl | found
        · exact Or.inl name
        · rcases ih S (k+1) xs tail (above_succ S k ok) found with old | fresh
          · exact Or.inl old
          · simp only [List.length_cons]; exact Or.inr ⟨by omega,by omega⟩
      · rw [ite_eq_right name] at found
        rcases List.mem_cons.mp found with rfl | found
        · exact Or.inr ⟨Nat.le_refl _,by simp⟩
        · let moved := xs.map (swap x k)
          have length : moved.length = n := by simpa [moved] using tail
          rcases ih (k :: S) (k+1) moved length (above_push S k ok) found with keep | fresh
          · rcases List.mem_cons.mp keep with rfl | old
            · exact Or.inr ⟨Nat.le_refl _,by simp⟩
            · exact Or.inl old
          · have eq : moved.length = xs.length := by simp [moved]
            simp only [List.length_cons]
            exact Or.inr ⟨by omega,by omega⟩

theorem range (S : List Nat) (k : Nat) (xs : List Nat) (ok : above S k) :
    ∀ i ∈ normalize S k xs, i ∈ S ∨ (k ≤ i ∧ i < k+xs.length) :=
  range_aux xs.length S k xs rfl ok

def stable (S : List Nat) (P : List Nat → Prop) : Prop :=
  ∀ i j, i ∉ S → j ∉ S → ∀ xs, P (xs.map (swap i j)) ↔ P xs

private theorem stable_cons (S : List Nat) (P : List Nat → Prop) (h : stable S P)
    (x : Nat) (found : x ∈ S) : stable S (fun xs => P (x :: xs)) := by
  intro i j ni nj xs
  have left : x ≠ i := fun eq => ni (eq ▸ found)
  have right : x ≠ j := fun eq => nj (eq ▸ found)
  have value := h i j ni nj (x :: xs)
  rw [List.map_cons,swap_else _ _ _ left right] at value
  exact value

private theorem stable_extend (S : List Nat) (P : List Nat → Prop) (h : stable S P) (x : Nat) :
    stable (x :: S) P := by
  intro i j ni nj xs
  exact h i j (fun y => ni (List.mem_cons_of_mem _ y)) (fun y => nj (List.mem_cons_of_mem _ y)) xs

private theorem invariance_aux (n : Nat) (S : List Nat) (k : Nat) (xs : List Nat) (size : xs.length = n)
    (ok : above S k) (P : List Nat → Prop) (stays : stable S P) :
    P (normalize S k xs) ↔ P xs := by
  induction n generalizing S k xs P with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    subst xs
    rw [normalize]
  | succ n ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      have tail : xs.length = n := Nat.succ.inj size
      rw [normalize]
      by_cases name : x ∈ S
      · rw [ite_eq_left name]
        exact ih S (k+1) xs tail (above_succ S k ok) _ (stable_cons S P stays x name)
      · rw [ite_eq_right name]
        have kNew : k ∉ S := fun h => Nat.lt_irrefl k (ok k h)
        have prior := stays x k name kNew (x :: xs)
        rw [List.map_cons,swap_left] at prior
        let moved := xs.map (swap x k)
        have m : moved.length = n := by simpa [moved] using tail
        exact (ih (k :: S) (k+1) moved m (above_push S k ok) _
          (stable_cons (k :: S) P (stable_extend S P stays k) k List.mem_cons_self)).trans prior

theorem invariant (S : List Nat) (k : Nat) (xs : List Nat) (ok : above S k)
    (P : List Nat → Prop) (stays : stable S P) :
    P (normalize S k xs) ↔ P xs :=
  invariance_aux xs.length S k xs rfl ok P stays

def alphabet (S : List Nat) (k : Nat) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, i ∈ S ∨ (next S ≤ i ∧ i < next S+k)

theorem bounded_exact (S : List Nat) (k : Nat) (P : List Nat → Prop) (stays : stable S P) :
    (∀ xs, xs.length ≤ k → P xs) ↔
      (∀ xs, xs.length ≤ k → alphabet S k xs → P xs) := by
  constructor
  · exact fun all xs len _ => all xs len
  · intro checked xs len
    have ok : above S (next S) := fun i mem => below_next S i mem
    apply (invariant S _ xs ok P stays).mp
    apply checked
    · rwa [length_eq]
    · intro i found
      rcases range S _ xs ok i found with old | ⟨low,upper⟩
      · exact Or.inl old
      · exact Or.inr ⟨low,by omega⟩

end Yulang.I143.C681.TagSlots
