import Fresh.EffectLinkSyntax

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

/-- Running out of evaluation depth is distinct from a stuck call.
    A type safety proof rules out the latter at every depth. -/
inductive Outcome (α : Type) where
  | timeout
  | stuck
  | ok (result : α)
  deriving Repr, DecidableEq

namespace Outcome
variable {α β : Type}

def bind (r : Outcome α) (k : α → Outcome β) : Outcome β :=
  match r with
  | .timeout => .timeout
  | .stuck => .stuck
  | .ok a => k a

def Safe (post : α → Prop) : Outcome α → Prop
  | .timeout => True
  | .stuck => False
  | .ok a => post a

theorem Safe.bind {p : α → Prop} {q : β → Prop} {a : Outcome α} {k : α → Outcome β}
    (h : a.Safe p) (next : ∀ x, p x → (k x).Safe q) : (a.bind k).Safe q := by
  cases a with
  | timeout => trivial
  | stuck => contradiction
  | ok x => exact next x h

theorem Safe.map {p q : α → Prop} {a : Outcome α} (h : a.Safe p)
    (f : ∀ x, p x → q x) : a.Safe q := by
  cases a with
  | timeout => trivial
  | stuck => contradiction
  | ok x => exact f x h

end Outcome

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
