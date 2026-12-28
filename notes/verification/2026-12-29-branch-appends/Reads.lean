import Yulang.RegisterCalls

/-! A suffix that only converts one register and returns its result.
    The conversion can fail and can produce an arbitrary observation. -/
namespace TerminalRead
variable {α β : Type}

def suffix (slots : List α) (i : Nat) (exit : Option α → β) : β :=
  exit slots[i]?

theorem after_jump (slots : List α) (consumed read : Nat)
    (empty : α) (exit : Option α → β) (other : consumed ≠ read) :
    suffix (slots.set consumed empty) read exit = suffix slots read exit := by
  simp only [suffix, Yulang.RegisterCalls.consume slots consumed read empty other]

theorem arm (slots : List α) (consumed read : Nat)
    (empty : α) (exit : Option α → β) (keep : Bool)
    (untaken : List α → β) (other : consumed ≠ read) :
    (if keep then suffix (slots.set consumed empty) read exit else untaken slots) =
    (if keep then suffix slots read exit else untaken slots) := by
  rw [after_jump _ _ _ _ _ other]

#print axioms after_jump
#print axioms arm
end TerminalRead
