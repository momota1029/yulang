/-! Comparing indexed and materialized child stacks in postorder.
A decoded node consumes a suffix in its original order. The element
assigned to each earlier index is fixed for the life of the image. -/
namespace Restore
variable {A : Type} (read : Nat → A) (node : List A → A)

def close {α : Type} (build : List α → α) (n : Nat) (stack : List α) : List α :=
  let base := stack.length - n
  stack.take base ++ [build (stack.drop base)]

theorem children (older pending : List Nat) :
    ((older ++ pending).drop ((older ++ pending).length - pending.length)).map read =
      pending.map read := by
  simp

theorem preserve (older pending : List Nat) :
    (older ++ pending).take ((older ++ pending).length - pending.length) = older := by
  simp

theorem reference (stack : List Nat) (id : Nat) :
    (stack ++ [id]).map read = stack.map read ++ [read id] := by simp

theorem close_exact (stack : List Nat) (n id : Nat)
    (defined : read id = node ((stack.drop (stack.length - n)).map read)) :
    (close (fun _ => id) n stack).map read = close node n (stack.map read) := by
  simp [close, defined]

#print axioms children
#print axioms preserve
#print axioms reference
#print axioms close_exact
end Restore

namespace Restore

variable {E : Type}

def kept (defs : List (Bool × E)) : List E :=
  (defs.filter Prod.fst).map Prod.snd

/-- Mark all referenced definitions and number just the marked slots
in definition order. Reading a referenced definition at its new index
yields the same element, hence its span is unchanged. -/
theorem dense_read (before after : List (Bool × E)) (x : E) :
    let defs := before ++ [(true, x)] ++ after
    (kept defs)[(kept before).length]? = defs[before.length]?.map Prod.snd := by
  simp [kept, List.filter_append, List.append_assoc]

theorem skip_private (before : List (Bool × E)) (x : E) :
    kept (before ++ [(false, x)]) = kept before := by
  simp [kept, List.filter_append]

#print axioms dense_read
#print axioms skip_private
end Restore
