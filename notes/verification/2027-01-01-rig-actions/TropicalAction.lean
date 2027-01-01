import Rig
import Tropical

namespace Matrix

/-- Instantiate the same matrix proof with both orders, preserving the
    previous representation of a missing edge. -/
def tropical (m : Bool) : Laws Tropical.Weight where
  zero := none
  plus := Tropical.plus m
  times := Tropical.times
  plus_zero := Tropical.plus_zero m
  plus_comm := Tropical.plus_comm m
  plus_assoc := Tropical.plus_assoc m
  times_assoc := Tropical.times_assoc
  times_zero := Tropical.times_zero
  zero_times := by
    intro a
    rw [Tropical.times_comm, Tropical.times_zero]
  plus_times := by
    intro a b c
    rw [Tropical.times_comm, Tropical.times_plus, Tropical.times_comm c a,
      Tropical.times_comm c b]
  times_plus := Tropical.times_plus m

theorem tropical_fold {I : Type} (m : Bool) (xs : List I) (a : Tropical.Matrix I)
    (x : Tropical.Vec I) (n : Nat) :
    Repeated.binary (Tropical.act m xs) (fun b => Tropical.mul m xs b b) a x n =
      Repeated.run (Tropical.act m xs) a x n :=
  fold (tropical m) xs a x n

#print axioms tropical
#print axioms tropical_fold

end Matrix
