/-! A selection observes a row only when its flag is true. The value may
    have a different type if the flag is false. All guards are evaluated
    separately and are kept even on the unused side of a join. -/
namespace MaskedJoin
variable {α β : Type}

def choose (c : Bool) (x y : α) := if c then x else y

def observe (payload : α) (keep : Bool) : Option α := if keep then some payload else none

theorem absent_left (c : Bool) (unused : β) (v : α) (keep : Bool) :
    choose c (observe (Sum.inr unused) false) (observe (Sum.inl v) keep) =
      (observe v (choose c false keep)).map Sum.inl := by
  cases c <;> cases keep <;> rfl

theorem absent_right (c : Bool) (v : α) (unused : β) (keep : Bool) :
    choose c (observe (Sum.inl v) keep) (observe (Sum.inr unused) false) =
      (observe v (choose c keep false)).map Sum.inl := by
  cases c <;> cases keep <;> rfl

theorem join (c : Bool) (a b : α) (x y : Bool) :
    choose c (observe a x) (observe b y) =
      observe (choose c a b) (choose c x y) := by
  cases c <;> rfl

theorem selected (xs : List β) (f g : β → Option α) (start : List α)
    (ok : ∀ x, f x = g x) :
    start ++ xs.filterMap f = start ++ xs.filterMap g := by
  rw [show f = g from funext ok]

#print axioms absent_left
#print axioms absent_right
#print axioms join
#print axioms selected
end MaskedJoin
