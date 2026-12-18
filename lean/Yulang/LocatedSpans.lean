import Yulang.MathRequests

/-! The paper renderer marks the final span sequence. A paragraph opener
precedes the marked range. Enter/leave take their font from its first
span. An opaque fragment can be empty or already include a paragraph. -/
namespace Yulang.LocatedSpans
open MathRequests

variable {α S C E R : Type}

structure Markers (α : Type) where
  active : Bool
  paragraph : α → Bool
  enter : α → α
  leave : α → α

inductive Fragment (m : Markers α) where
  | inline (p : α)
  | display (p : α) (kind : m.paragraph p = false)
  | paragraph (p : α) (kind : m.paragraph p = true) (tail : List α)
  | inlines (xs : List α)
  | blocks (xs : List α)

def located (m : Markers α) : List α → List α
  | [] => []
  | p::ps => if m.active then m.enter p :: p :: (ps ++ [m.leave p]) else p::ps

def paragraphs (m : Markers α) : List α → List α
  | [] => []
  | p::ps => if m.paragraph p then p :: located m ps else located m (p::ps)

def generic (m : Markers α) : Fragment m → List α
  | .inline p => located m [p]
  | .display p _ => paragraphs m [p]
  | .paragraph p _ xs => paragraphs m ([p] ++ xs)
  | .inlines xs => located m xs
  | .blocks xs => paragraphs m xs

def one (m : Markers α) (p : α) :=
  if m.active then [m.enter p, p, m.leave p] else [p]

def specialized (m : Markers α) : Fragment m → List α
  | .inline p | .display p _ => one m p
  | .paragraph p _ xs => p :: located m xs
  | .inlines xs => located m xs
  | .blocks xs => paragraphs m xs

theorem same (m : Markers α) : specialized m = generic m := by
  funext f
  cases f <;> simp_all [specialized, generic, one, paragraphs, located]

/-- Formation (including reading typography) stays before marking.
All later consumers see the same spans, state, trace and failures. -/
theorem preserve (m : Markers α) (make : Step S C E (Fragment m))
    (consume : List α → Step S C E R) :
    MathRequests.bind make (consume ∘ specialized m) =
    MathRequests.bind make (consume ∘ generic m) := by
  rw [same]

end Yulang.LocatedSpans
