import Yulang.Directed

namespace Shallow
open Yulang.Directed
variable {n : Nat} {K P R A B : Type}

/-- Selection has taken place. The raw continuation is given to the
    operation arm, without reapplying either this catch or its normal arm. -/
theorem once [DecidableEq K] (keys : List K) (o : Occurrence n K)
    (hit : Capturable keys o) (payload : P) (answer : P → R)
    (resume : R → Computation n K P R A)
    (normal next : A → Computation n K P R B) :
    Computation.shallowHandle keys normal (fun _ x k => (k (answer x)).bind next)
      (.request o payload resume) = (resume (answer payload)).bind next := by
  simp [Computation.shallowHandle, hit]

/-- Move the extra arm slots and any required owner copy from the
    right end to the front of the suffix. Neither sequence is reversed. -/
theorem pushPrefix (owner arm copy suffix : List A) (x : A) :
    let tmp := suffix ++ (arm ++ copy)
    let cut := tmp.length - (arm.length + copy.length)
    owner ++ (tmp.drop cut ++ tmp.take cut) ++ [x] =
      (owner ++ arm) ++ (copy ++ suffix ++ [x]) := by
  dsimp
  simp [List.append_assoc]

/-- The physical position of a younger mark changes by the same
    shift as the suffix, preserving its relative slot. -/
theorem rebase (base slot shift : Nat) (h : base ≤ slot) :
    slot - base + (base + shift) = slot + shift := by omega

theorem restored (owner extras : List A) (v : A) :
    (owner ++ extras).take owner.length ++ [v] = owner ++ [v] := by simp

/-- A callee may be taken when its actual and all later inputs avoid its slot. -/
theorem lastRead (slots : Nat → A) (i : Nat) (empty : A)
    (future : List Nat) (dead : i ∉ future) :
    future.map (fun j => if j = i then empty else slots j) = future.map slots := by
  apply List.map_congr_left
  intro j hj
  have h : j ≠ i := fun e => dead (e ▸ hj)
  simp [h]

/-- A handler that ignores its continuation needs no suspended state. -/
theorem discard [DecidableEq K] (keys : List K) (o : Occurrence n K)
    (hit : Capturable keys o) (payload : P)
    (resume : R → Computation n K P R A)
    (normal : A → Computation n K P R B) (done : P → Computation n K P R B) :
    Computation.shallowHandle keys normal (fun _ x _ => done x)
      (.request o payload resume) = done payload := by
  simp [Computation.shallowHandle, hit]

#print axioms discard
#print axioms once
#print axioms pushPrefix
#print axioms rebase
#print axioms restored
#print axioms lastRead
end Shallow
