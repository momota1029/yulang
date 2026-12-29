import Std

namespace RecursiveWindows
variable {V : Type}

-- The argument list already reflects consumption in source order.
-- External handlers and depth include the caller's pending exits.
structure Snapshot (V : Type) where
  saved : List V
  frame : List V
  pending : List Nat
  used : Nat
  root : Nat
  localCount : Nat

def stage (s : Snapshot V) (callee : V) (args : List V) (cost root : Nat) : Snapshot V :=
  let staged := s.frame ++ (callee :: args)
  { s with frame := staged.drop s.frame.length, used := s.used + cost,
           root := root, localCount := 0 }

def replace (s : Snapshot V) (callee : V) (args : List V) : Snapshot V :=
  { s with frame := callee :: args, localCount := 0 }

theorem same (s : Snapshot V) (callee : V) (args : List V) (cost root : Nat)
    (free : cost = 0) (stable : root = s.root) :
    stage s callee args cost root = replace s callee args := by
  simp [stage, replace, free, stable]

-- Repeated or permuted reads refer to the same old window.
theorem arguments (s : Snapshot V) (callee : V)
    (indices : List (Fin s.frame.length)) (k : Nat) :
    (replace s callee (indices.map s.frame.get)).frame[k+1]? =
      indices[k]?.map s.frame.get := by
  simp [replace]

#print axioms same
#print axioms arguments
end RecursiveWindows
