import Std

/-! A single normal Leave followed by a successful step and a new
    installation of the same table at the same frame and stack rank.
    The head of each list is its top. -/
namespace Yulang.Advance

abbrev Columns := Nat → List Nat

def install (arms : Nat → Bool) (rank : Nat) (cols : Columns) : Columns :=
  fun key => if arms key then rank :: cols key else cols key

def remove (arms : Nat → Bool) (cols : Columns) : Columns :=
  fun key => if arms key then (cols key).tail else cols key

theorem restore (arms : Nat → Bool) (rank : Nat) (cols : Columns) :
    remove arms (install arms rank cols) = cols := by
  funext key
  cases h : arms key <;> simp [install, remove, h]

structure State (α : Type) where
  marks : List Nat
  positions : List Nat
  cols : Columns
  serial : Nat
  slots : List α

/-- The body returns unit above the old item. The increment replaces
    the position register, discarding all later registers. -/
def ordinary {α : Type} (s : State α) (arms : Nat → Bool)
    (below : Nat) (unit next item : α) : State α :=
  let marks := s.marks.tail
  let positions := s.positions.tail
  let columns := remove arms s.cols
  let returned := (s.slots.take (below + 2)) ++ [unit]
  ⟨(s.serial + 1) :: marks, marks.length :: positions,
   install arms positions.length columns, s.serial + 1,
   returned.take below ++ [next, item]⟩

theorem advance {α : Type} (arms : Nat → Bool) (marks positions : List Nat)
    (cols : Columns) (serial oldId : Nat) (front temps : List α)
    (index oldItem unit next item : α) :
    let active := install arms positions.length cols
    let whereAt := marks.length :: positions
    let s : State α := ⟨oldId :: marks, whereAt, active, serial,
                        front ++ [index, oldItem] ++ temps⟩
    ordinary s arms front.length unit next item =
      ⟨(serial + 1) :: marks, whereAt, active, serial + 1, front ++ [next, item]⟩ := by
  dsimp [ordinary]
  rw [restore]
  have h : front.length + 2 = (front ++ [index, oldItem]).length := by simp
  rw [h, List.take_left, List.append_assoc, List.take_left]

#print axioms restore
#print axioms advance
end Yulang.Advance
