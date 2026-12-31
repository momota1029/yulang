import Std

/-! One checked store, two names for the array and a pure computation that
    may decline. A declined iteration is restarted with its original bank. -/
namespace Yulang.LoopMemory.Forward

abbrev Bank (n : Nat) := Vector Int64 n

def select (old : Int64) (fresh : Bool) (i j : Nat) (x : Int64) :=
  if fresh && j == i then x else old

theorem read {n : Nat} (xs : Bank n) (i j : Fin n) (x : Int64) (fresh : Bool) :
    select xs[i.val] fresh i.val j.val x =
    (if fresh then xs.set j.val x j.isLt else xs)[i.val] := by
  cases fresh <;> simp [select, Vector.getElem_set]

def commit {n : Nat} (xs : Bank n) (j : Nat) (x : Int64) (answer : Option Int64) :=
  if h : j < n then
    answer.map (fun y => (xs.set j x h, y))
  else none

theorem same {n : Nat} (xs : Bank n) (j : Nat) (x : Int64)
    (k : Int64 → Option Int64) :
    commit xs j x (k x) =
    if h : j < n then
      let ys := xs.set j x h
      (k ys[j]).map (fun y => (ys, y))
    else none := by
  by_cases h : j < n <;> simp [commit, h]

#print axioms read
#print axioms same
end Yulang.LoopMemory.Forward
