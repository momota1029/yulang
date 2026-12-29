import Std

namespace SearchGate

structure Gate where
  remaining : Nat
  attempts : Nat

def initial (depth n : Nat) : Gate := ⟨depth, n⟩

def below (g : Gate) (depth step : Nat) : Gate :=
  ⟨depth - step, g.attempts - 1⟩

theorem descends (g : Gate) {d step : Nat}
    (active : 0 < d) (allowed : d ≤ g.remaining)
    (positive : 0 < step) (tries : 0 < g.attempts) :
    (below g d step).remaining < g.remaining ∧
    (below g d step).attempts < g.attempts := by
  simp only [below]
  omega

variable {α : Type}

def run (ordinary : α) (result : Option α) (g : Gate) (depth : Nat) :=
  if depth ≤ g.remaining then result.getD ordinary else ordinary

theorem same (ordinary : α) (result : Option α)
    (ok : ∀ x, result = some x → x = ordinary)
    (g : Gate) (d : Nat) : run ordinary result g d = ordinary := by
  unfold run
  split
  · cases h : result with
    | none => rfl
    | some x => exact ok x h
  · rfl

theorem reset (ordinary : α) (result : Option α)
    (ok : ∀ x, result = some x → x = ordinary)
    (g : Gate) (d depth n : Nat) :
    run ordinary result (initial depth n) d = run ordinary result g d :=
  (same _ _ ok _ _).trans (same _ _ ok _ _).symm

#print axioms descends
#print axioms same
#print axioms reset
end SearchGate
