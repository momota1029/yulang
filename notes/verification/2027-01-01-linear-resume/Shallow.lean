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

/-- The arm keeps its prefix below the resumed computation. The rest of
    the registers only change their base. -/
theorem pushPrefix (owner suffix : List A) (x : A) :
    (owner ++ (owner ++ suffix)) ++ [x] =
      owner ++ ((owner ++ suffix) ++ [x]) := by simp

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

#print axioms once
#print axioms pushPrefix
#print axioms restored
#print axioms lastRead
end Shallow
