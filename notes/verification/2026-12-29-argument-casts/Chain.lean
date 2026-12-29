import Yulang.RegisterCalls

/-! A source register followed only by unary conversions and copies
    into later temporaries. Each instruction reads the previous result. -/
namespace ReturnChain
variable {α : Type}

def run (slots : List α) (src : Nat) : List (Nat × (α → Option α)) → Option α
  | [] => slots[src]?
  | (dst, convert) :: rest =>
    if dst ≤ slots.length then do
      let x ← slots[src]?
      let y ← convert x
      run (slots.take dst ++ [y]) dst rest
    else none

theorem one_input (steps : List (Nat × (α → Option α))) (a b : List α)
    (src : Nat) (len : a.length = b.length) (same : a[src]? = b[src]?) :
    run a src steps = run b src steps := by
  induction steps generalizing a b src with
  | nil => exact same
  | cons step rest ih =>
    obtain ⟨dst, convert⟩ := step
    simp only [run, same, len]
    split
    · rename_i inBounds
      have ha : dst ≤ a.length := by omega
      cases b[src]? with
      | none => rfl
      | some x =>
        cases hx : convert x with
        | none => simp [hx]
        | some y =>
          simp only [Option.bind_eq_bind, Option.bind_some, hx]
          apply ih
          · simp [len]
          · rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_append_right (by simp only [List.length_take]; omega)]
            simp [len]
    · rfl

theorem consume (steps : List (Nat × (α → Option α))) (slots : List α)
    (dead src : Nat) (empty : α) (other : dead ≠ src) :
    run (slots.set dead empty) src steps = run slots src steps :=
  one_input steps _ _ _ (by simp) (Yulang.RegisterCalls.consume slots dead src empty other)

#print axioms one_input
#print axioms consume
end ReturnChain
