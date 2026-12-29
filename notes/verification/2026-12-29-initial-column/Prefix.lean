import Yulang.RegisterLoops

/-! One portable step, then a checked prefix of the remaining items.
    The first cell update and counters are part of the carried state. -/
namespace FirstColumn
open Yulang.RegisterLoops
variable {State Item Answer : Type}

theorem tail (step : State → Item → Except Answer State)
    (first rest : State → Item → Option State)
    (firstSound : ∀ s x t, first s x = some t → step s x = .ok t)
    (restSound : ∀ s x t, rest s x = some t → step s x = .ok t)
    (s t : State) (x : Item) (xs : List Item)
    (h : first s x = some t) (n : Nat) :
    let saved := advance rest n t xs
    run step saved.1 saved.2 = run step s (x :: xs) := by
  simpa only [run, firstSound s x t h] using resume step rest restSound n t xs

theorem failed (first : State → Item → Option State)
    (s : State) (x : Item) (xs : List Item) (h : first s x = none) :
    advance first 1 s (x :: xs) = (s, x :: xs) := by
  simp [advance, h]

#print axioms tail
#print axioms failed
end FirstColumn
