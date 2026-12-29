import Std

namespace CurriedComparison
variable {X Y R Guard : Type}

-- The temporary function carries lexical owners but its only consumer
-- is a second, strict application. Inputs and the result are inert.
structure Pending (X Y R Guard : Type) where
  owners : List Guard
  f : X → Y → R
  first : X

def supply (p : Pending X Y R Guard) (arg : Y)
    (protect : List Guard → R → R) : R :=
  protect p.owners (p.f p.first arg)

theorem adjacent (owners : List Guard) (f : X → Y → R) (x : X) (y : Y)
    (protect : List Guard → R → R)
    (plain : ∀ r, protect owners r = r) :
    supply ⟨owners, f, x⟩ y protect = f x y := plain _

theorem unchanged (run : X → R) (tryPair : X → Option R)
    (same : ∀ x r, tryPair x = some r → r = run x) (x : X) :
    (tryPair x).getD (run x) = run x := by
  cases h : tryPair x with
  | none => rfl
  | some r => exact same x r h

#print axioms adjacent
#print axioms unchanged
end CurriedComparison
