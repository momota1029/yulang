import Yulang.ExposureExecution

/-!
# From interleaved requests to the actual initial stack

Each role has its own reference list. The implementation receives one
list of pairs and marks two bits in a single sweep. Pushing only the
positive entries in port order gives exactly the top-first stack of
the abstract three-mode traversal, including when roots repeat.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure

open WeakDisplays (Demands Role)
abbrev Requests := List (Nat × Role)

def wanted (xs : Requests) (r : Role) :=
  xs.filterMap fun (i,s) => if r = s then some i else none

def separate (xs : Requests) : Demands := ⟨wanted xs .display, wanted xs .debug⟩

theorem given_iff (xs : Requests) (r : Role) (i : Nat) :
    i ∈ given (separate xs) r ↔ (i,r) ∈ xs := by
  have req : given (separate xs) r = wanted xs r := by cases r <;> rfl
  rw [req, wanted, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,s⟩,mem,h⟩
    by_cases h' : r = s
    · subst s
      simp at h
      exact h ▸ mem
    · simp [h'] at h
  · exact fun h => ⟨(i,r),h,by simp⟩

def scatter (a : Array Pair) (xs : Requests) :=
  xs.foldl (fun t (i,r) => t.modify i (· ||| bit r)) a

theorem scatter_size (a : Array Pair) (xs : Requests) : (scatter a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (scatter (a.modify x.1 (· ||| bit x.2)) xs).size = _
    rw [ih, Array.size_modify]

theorem scatter_iff (a : Array Pair) (xs : Requests) (r : Role) {i : Nat} (h : i < a.size) :
    (Packed.read (scatter a xs) i).getLsbD (slot r) ↔
      (Packed.read a i).getLsbD (slot r) ∨ (i,r) ∈ xs := by
  induction xs generalizing a with
  | nil => simp [scatter]
  | cons x xs ih =>
    obtain ⟨j,s⟩ := x
    change (Packed.read (scatter (mark a s [j]) xs) i).getLsbD (slot r) ↔ _
    rw [ih _ (by simpa [mark_size]), mark_iff _ _ _ _ h]
    simp [eq_comm (a := s) (b := r), and_comm,or_assoc]

theorem table_eq (g : Layout) (xs : Requests) :
    scatter (Array.replicate g.size 0) xs = roots g (separate xs) := by
  apply Array.ext (by simp [scatter_size,roots,mark_size])
  intro i hi he
  have lt : i < g.size := by simpa [scatter_size] using hi
  have both (r : Role) :
      (Packed.read (scatter (Array.replicate g.size 0) xs) i).getLsbD (slot r) =
      (Packed.read (roots g (separate xs)) i).getLsbD (slot r) := by
    rw [Bool.eq_iff_iff,scatter_iff _ _ _ (by simpa),roots_iff _ _ _ lt,given_iff]
    simp [Packed.read,lt]
  simp only [Packed.read,Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem he,Option.getD_some] at both
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact both .display
  · exact both .debug

def compact (a : Array Pair) (n : Nat) :=
  (List.range n).filterMap fun i =>
    let w := Packed.read a i
    if w = 0 then none else some (3*i, w)

theorem pushes (a : Array Pair) (n : Nat) :
    compact a n = ((List.range (3*n)).filterMap fun k =>
      if seed a k = 0 then none else some (k,seed a k)) := by
  induction n with
  | zero => simp [compact]
  | succ n ih =>
    have pos : seed a (3*n) = Packed.read a n := by
      change seed a (key (.inspect (n,true))) = _
      simp [seed]
    have neg : seed a (3*n+1) = 0 := by
      change seed a (key (.inspect (n,false))) = _
      simp [seed]
    have pred : seed a (3*n+2) = 0 := by
      change seed a (key (.follow n)) = _
      simp [seed]
    unfold compact at *
    rw [Nat.mul_succ,List.range_succ,List.range_succ,List.range_succ,List.range_succ]
    simp only [List.filterMap_append,ih]
    by_cases h : Packed.read a n = 0 <;>
      simp [List.filterMap_cons,pos,neg,pred,h]

def prepare (g : Layout) (xs : Requests) : Packed.Buffer 2 :=
  let a := scatter (Array.replicate g.size 0) xs
  ⟨Array.replicate (3*g.size) 0,(compact a g.size).reverse⟩

theorem prepare_eq (g : Layout) (xs : Requests) :
    prepare g xs = initial g (separate xs) := by
  simp only [prepare,initial,Packed.initial,table_eq g xs,pushes,size]

end Yulang.UnifiedInference.SccProjection.Exposure
