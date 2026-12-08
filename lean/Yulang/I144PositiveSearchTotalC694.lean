import Yulang.I144PositiveCompilerStabilityC694

namespace Yulang.I144.C694.Search

def Regular (k : Nat → Nat × Option α) : Prop :=
  shiftLaw k ∧ ∃ c, ready (k c)

def Settles (m : Search α) : Prop :=
  ∀ {β : Type} (k : α → Nat → Nat × Option β),
    (∀ a, Regular (k a)) → ∃ c, ready (m.run k c)

theorem ready_shift (o : Nat × Option α) (d : Nat) (h : ready o) :
    ready (shift d o) := by
  rcases h with h | h
  · left
    change 0 < o.1+d
    omega
  · exact Or.inr h

theorem regular_large (k : Nat → Nat × Option α) (law : shiftLaw k)
    (b c : Nat) (le : b ≤ c) (good : ready (k b)) : ready (k c) := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,law b d good]
  exact ready_shift _ _ good

theorem traverse_settles (k : α → Nat → Nat × Option β)
    (hk : ∀ a, Regular (k a)) (xs : List α) : ∃ c, ready (traverse k xs c) := by
  induction xs with
  | nil => exact ⟨1,Or.inl (Nat.zero_lt_succ 0)⟩
  | cons a as ih =>
    obtain ⟨ca,ha⟩ := (hk a).2
    obtain ⟨cb,hb⟩ := ih
    let extra := cb+1
    have runEq : k a (ca+extra) = shift extra (k a ca) := (hk a).1 ca extra ha
    refine ⟨ca+extra+1,?_⟩
    cases hr : (k a ca).2 with
    | some x =>
      simp only [traverse,runEq,shift,hr,ready,Option.isSome_some,or_true]
    | none =>
      have bound : cb ≤ (k a ca).1+extra := by dsimp [extra]; omega
      have tail := regular_large (traverse k as) (traverse_stable k (fun a => (hk a).1) as)
        cb ((k a ca).1+extra) bound hb
      simpa only [traverse,runEq,shift,hr] using tail

theorem lift_settles (x : Option α) : (Search.lift x).Settles := by
  intro β k hk
  cases x with
  | none => exact ⟨1,Or.inl (Nat.zero_lt_succ 0)⟩
  | some y => exact (hk y).2

theorem pure_settles (x : α) : (pure x : Search α).Settles := by
  intro β k hk
  exact (hk x).2

theorem bind_settles (m : Search α) (f : α → Search β) (hm : m.Settles)
    (fs : ∀ x, (f x).Stable) (ft : ∀ x, (f x).Settles) :
    (Search.bind m f).Settles := by
  intro γ k hk
  exact hm (fun a c => (f a).run k c)
    (fun a => ⟨fs a k (fun b => (hk b).1),ft a k hk⟩)

theorem choose_settles (xs : List α) : (choose xs).Settles :=
  fun k hk => traverse_settles k hk xs

theorem assignments_settle (pool : List α) (m : Nat) : (assignments pool m).Settles := by
  induction m with
  | zero => intro β k hk; exact (hk Fin.elim0).2
  | succ m ih =>
    let prepend (a : α) (as : Fin m → α) (i : Fin (m+1)) : α := Fin.cases a as i
    let step (a : α) := Search.bind (assignments pool m) (fun as =>
      Search.pure (prepend a as))
    change (Search.bind (choose pool) step).Settles
    refine bind_settles _ _ (choose_settles pool) ?_ ?_
    · intro a
      exact bind_stable _ _ (assignments_stable pool m) fun _ => lift_stable _
    · intro a
      exact bind_settles _ _ ih (fun _ => lift_stable _) (fun _ => pure_settles _)

theorem first_settles (m : Search α) (h : m.Settles) : ∃ c, ready (m.first c) := by
  apply h
  intro a
  refine ⟨?_,⟨0,Or.inr rfl⟩⟩
  intro c d _
  rfl

theorem final_tail (m : Search α) (stable : m.Stable) (finite : m.Settles) :
    ∃ c, ready (m.first c) ∧ ∀ d, m.first (c+d) = shift d (m.first c) := by
  obtain ⟨c,h⟩ := first_settles m finite
  exact ⟨c,h,fun d => first_stable m stable c d h⟩

end Yulang.I144.C694.Search
