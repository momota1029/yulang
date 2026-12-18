import Std

/-! Already rendered and numbered occurrences in a single output. A handle
does not itself register anything. The handler's answer is attached to a
post in a fragment, which its caller can copy or discard. -/
namespace Yulang.NamedReference

inductive Event (α : Type) where
  | read (key : String)
  | post (key : String) (caption : α)

variable {α : Type} (key : String)

def posts (xs : List (Event α)) : List α :=
  xs.filterMap fun
    | .read _ => none
    | .post name caption => if name == key then some caption else none

inductive Answer (α : Type) where
  | missing
  | found (caption : α)
  | duplicate

def resolve (xs : List (Event α)) : Answer α :=
  match posts key xs with
  | [] => .missing
  | [caption] => .found caption
  | _ :: _ :: _ => .duplicate

theorem read_invariant (left right : List (Event α)) (name : String) :
    resolve key (left ++ .read name :: right) = resolve key (left ++ right) := by
  simp [resolve, posts]

theorem forward_backward (left right : List (Event α)) (caption : α)
    (before : posts key left = []) (after : posts key right = []) :
    resolve key (.read key :: (left ++ [.post key caption] ++ right ++ [.read key])) =
      .found caption := by
  simp only [posts, beq_iff_eq] at before after
  simp [resolve, posts, before, after]

theorem copied (body : List (Event α)) (caption : α)
    (once : posts key body = [caption]) :
    resolve key (body ++ body) = .duplicate := by
  simp [posts] at once
  simp [resolve, posts, once]

end Yulang.NamedReference
