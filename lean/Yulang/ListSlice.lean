/-!
# Reading a list with a range (§3.2)

The range supplies its first included position and an optional exclusive
stop. Convert an inclusive end in ℤ before clipping to the list length.
The model starts after resolving the receiver and key.
-/
namespace Yulang.ListSlice

def clip (n : Nat) (i : Int) := min n i.toNat

def stop (n : Nat) (last : Option Int) (inclusive : Bool) : Nat :=
  match last with
  | none => n
  | some i => clip n (if inclusive then i + 1 else i)

def read (xs : List α) (first : Int) (last : Option Int) (inclusive : Bool) : List α :=
  let start := clip xs.length first
  (xs.drop start).take (stop xs.length last inclusive - start)

theorem length (xs : List α) (first : Int) (last : Option Int) (inclusive : Bool) :
    (read xs first last inclusive).length =
      stop xs.length last inclusive - clip xs.length first := by
  have h : stop xs.length last inclusive ≤ xs.length := by
    cases last <;> simp [stop, clip] <;> omega
  simp only [read, List.length_take, List.length_drop]
  omega

theorem position (xs : List α) (first : Int) (last : Option Int) (inclusive : Bool)
    (i : Nat) (valid : i < (read xs first last inclusive).length) :
    (read xs first last inclusive)[i]? = xs[clip xs.length first + i]? := by
  rw [length] at valid
  simp [read, valid]

theorem covers (xs : List α) (first : Int) (last : Option Int) (inclusive : Bool) (i : Nat) :
    (clip xs.length first ≤ i ∧ i < stop xs.length last inclusive) ↔
    (i < xs.length ∧ first ≤ (i : Int) ∧
      match last with
      | none => True
      | some j => if inclusive then (i : Int) ≤ j else (i : Int) < j) := by
  cases last <;> cases inclusive <;> simp [clip, stop] <;> omega

/-- The input is already segmented into extended grapheme clusters. -/
def readText (xs : List String) (first : Int) (last : Option Int) (inclusive : Bool) : String :=
  String.join (read xs first last inclusive)

theorem text_empty (xs : List String) (first : Int) (last : Option Int) (inclusive : Bool)
    (disjoint : stop xs.length last inclusive ≤ clip xs.length first) :
    readText xs first last inclusive = "" := by
  simp [readText, read, Nat.sub_eq_zero_of_le disjoint]

theorem text_tail (head : String) (tail : List String) :
    readText (head :: tail) 1 none true = String.join tail := by
  simp [readText, read, clip, stop]

/-- Predicate replies have already been evaluated in traversal order. -/
def filterResults (items : List (α × Bool)) : List α :=
  items.filterMap fun (x, keep) => if keep then some x else none

theorem zip_length (xs : List α) (ys : List β) :
    (xs.zip ys).length = min xs.length ys.length := by
  simp

theorem enumerate_length (xs : List α) : ((List.range xs.length).zip xs).length = xs.length := by
  simp

end Yulang.ListSlice
