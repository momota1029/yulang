import Yulang.GeneralDeclarativeI65I74ProjectedBoundTable496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
namespace FiniteClosure496

abbrev Graph := Nat → Nat → Bool

inductive Walk (g : Graph) : Nat → Nat → Prop where
  | step : g a b = true → Walk g a b
  | along : Walk g a b → Walk g b c → Walk g a c

def ClosedAt (g : Graph) (pivot : Nat) : Prop :=
  ∀ a b, g a pivot = true → g pivot b = true → g a b = true

def Contained (g : Graph) (names : List Nat) : Prop :=
  ∀ a b, g a b = true → a ∈ names ∧ b ∈ names

def via (g : Graph) (k : Nat) : Graph :=
  fun a b => g a b || (g a k && g k b)

def close : List Nat → Graph → Graph
  | [],g => g
  | k::ks,g => via (close ks g) k

theorem via_eq {g : Graph} {k a b : Nat} :
    via g k a b = true ↔ g a b = true ∨ (g a k = true ∧ g k b = true) := by
  simp [via]

theorem via_closed_new (g : Graph) (k : Nat) : ClosedAt (via g k) k := by
  intro a b x y
  have first : g a k = true := (via_eq.mp x).elim id And.left
  have last : g k b = true := (via_eq.mp y).elim id And.right
  exact via_eq.mpr (.inr ⟨first,last⟩)

theorem via_closed_old {g : Graph} {m : Nat} (old : ClosedAt g m) (k : Nat) :
    ClosedAt (via g k) m := by
  intro a b first last
  rcases via_eq.mp first with am|⟨ak,km⟩ <;> rcases via_eq.mp last with mb|⟨mk,kb⟩
  · exact via_eq.mpr (.inl (old a b am mb))
  · exact via_eq.mpr (.inr ⟨old a k am mk,kb⟩)
  · exact via_eq.mpr (.inr ⟨ak,old k b km mb⟩)
  · exact via_eq.mpr (.inr ⟨ak,kb⟩)

theorem close_closed_at {g : Graph} {names : List Nat} {k : Nat} (seen : k ∈ names) :
    ClosedAt (close names g) k := by
  induction names with
  | nil => cases seen
  | cons x xs ih =>
    rcases List.mem_cons.mp seen with rfl|inside
    · exact via_closed_new _ _
    · exact via_closed_old (ih inside) x

theorem close_preserves {g : Graph} (names : List Nat) {a b : Nat} (edge : g a b = true) :
    close names g a b = true := by
  induction names with
  | nil => exact edge
  | cons x xs ih => exact via_eq.mpr (.inl ih)

theorem close_contained {g : Graph} {names : List Nat} (support : Contained g names)
    (pivots : List Nat) : Contained (close pivots g) names := by
  induction pivots with
  | nil => exact support
  | cons p rest ih =>
    intro a b reach
    rcases via_eq.mp reach with here|⟨first,last⟩
    · exact ih a b here
    · exact ⟨(ih a p first).1,(ih p b last).2⟩

theorem close_sound {g : Graph} (names : List Nat) {a b : Nat}
    (edge : close names g a b = true) : Walk g a b := by
  induction names generalizing a b with
  | nil => exact .step edge
  | cons k rest ih =>
    rcases via_eq.mp edge with base|⟨first,last⟩
    · exact ih base
    · exact .along (ih first) (ih last)

theorem close_complete {g : Graph} {names : List Nat} (support : Contained g names) {a b : Nat}
    (path : Walk g a b) : close names g a b = true := by
  induction path with
  | step e => exact close_preserves names e
  | along _ _ first last =>
    exact close_closed_at ((close_contained support names _ _ first).2) _ _ first last

theorem close_exact {g : Graph} {names : List Nat} (support : Contained g names) (a b : Nat) :
    close names g a b = true ↔ Walk g a b :=
  ⟨close_sound names,close_complete support⟩

end FiniteClosure496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414
