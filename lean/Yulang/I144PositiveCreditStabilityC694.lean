import Yulang.I144PositiveBacktrackC694

namespace Yulang.I144.C694.Search

def ready (out : Nat × Option α) : Prop := 0 < out.1 ∨ out.2.isSome = true

def shift (d : Nat) (out : Nat × Option α) : Nat × Option α :=
  (out.1+d,out.2)

def shiftLaw (k : Nat → Nat × Option α) : Prop :=
  ∀ c d, ready (k c) → k (c+d) = shift d (k c)

def Stable (m : Search α) : Prop :=
  ∀ {β : Type} (k : α → Nat → Nat × Option β),
    (∀ a, shiftLaw (k a)) → shiftLaw (m.run k)

theorem traverse_at_zero (k : α → Nat → Nat × Option β) (xs : List α) :
    traverse k xs 0 = (0,none) := by cases xs <;> rfl

theorem traverse_stable (k : α → Nat → Nat × Option β)
    (hk : ∀ a, shiftLaw (k a)) (xs : List α) : shiftLaw (traverse k xs) := by
  intro c d h
  induction xs generalizing c with
  | nil => rfl
  | cons a as ih =>
    cases c with
    | zero => simp [traverse,ready] at h
    | succ c =>
      rw [show c+1+d = (c+d)+1 by omega]
      cases reason : (k a c).2 with
      | some v =>
        have h0 : ready (k a c) := Or.inr (by simp [reason])
        have law := hk a c d h0
        simp only [traverse,law,shift,reason]
      | none =>
        have pos : 0 < (k a c).1 := by
          by_cases good : 0 < (k a c).1
          · exact good
          · have eq : (k a c).1 = 0 := by omega
            simp [traverse,reason,eq,traverse_at_zero,ready] at h
        have law := hk a c d (Or.inl pos)
        have tailReady : ready (traverse k as (k a c).1) := by
          simpa only [traverse,reason] using h
        have tail := ih _ tailReady
        simp only [traverse,law,shift,reason,tail]

theorem lift_stable (v : Option α) : (Search.lift v).Stable := by
  intro β k hk c d h
  cases v with
  | none => rfl
  | some a => exact hk a c d h

theorem bind_stable (m : Search α) (f : α → Search β) (hm : m.Stable)
    (hf : ∀ x, (f x).Stable) : (Search.bind m f).Stable := by
  intro γ k hk
  exact hm (fun a c => (f a).run k c) (fun a => hf a k hk)

theorem choose_stable (xs : List α) : (choose xs).Stable :=
  fun k hk => traverse_stable k hk xs

theorem assignments_stable (pool : List α) (m : Nat) : (assignments pool m).Stable := by
  induction m with
  | zero =>
    intro β k hk
    exact hk Fin.elim0
  | succ m ih =>
    let prepend (a : α) (as : Fin m → α) (i : Fin (m+1)) : α :=
      Fin.cases a as i
    change (Search.bind (choose pool) (fun a =>
      Search.bind (assignments pool m) (fun as => Search.lift (some (prepend a as))))).Stable
    exact bind_stable _ _ (choose_stable pool) fun _ =>
      bind_stable _ _ ih fun _ => lift_stable _

theorem first_stable (m : Search α) (h : m.Stable) : shiftLaw m.first := by
  apply h
  intro a c d _
  rfl

theorem first_success_persists (m : Search α) (h : m.Stable) (c d : Nat) (a : α)
    (yes : (m.first c).2 = some a) :
    m.first (c+d) = ((m.first c).1+d,some a) := by
  have hot := first_stable m h c d (Or.inr (by simp [yes]))
  simpa only [shift,yes] using hot

end Yulang.I144.C694.Search
