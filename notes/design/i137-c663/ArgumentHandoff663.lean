import Yulang.I137C663Gap

namespace ArgumentHandoff663

open I137Gap663

inductive TailAction (α : Type) where
  | handBack (original : α)
  | deeper (original : α)
  deriving DecidableEq, Repr

/-- The early branch of the pinned tail_normalized, before evaluating
the postfix/nesting/ordinary tail branches. The handoff returns the
same Item rather than discarding or rebuilding its trivia. -/
def selectEarly {α : Type} (payloadBoundary activeOrLineStop armStop : Bool)
    (mode : Mode) (leading : List Trivia) (original : α) : TailAction α :=
  if payloadBoundary then .handBack original
  else if activeOrLineStop then .handBack original
  else if armStop then .handBack original
  else if mode == .none && !grammarEmpty leading then .handBack original
  else .deeper original

/-- No later branch, including nesting recovery, can run here when
the current nested ML argument reaches any nonempty ordinary leading.
The next branch can consume it only after the caller receives the
same unused Item back. -/
theorem ml_argument_never_consumes_following_trivia {α : Type}
    (boundary stop arm : Bool) (leading : List Trivia) (h : leading ≠ [])
    (source : α) : selectEarly boundary stop arm .none leading source = .handBack source := by
  cases leading with
  | nil => contradiction
  | cons t ts =>
    cases boundary <;> cases stop <;> cases arm <;> rfl

theorem nested_argument_returns_the_final_linefeed (line : Nat)
    (priorStop : Bool) (raw : List UInt8) :
    selectEarly false priorStop false .none [.newline ['\n']] (line,raw) = .handBack (line,raw) :=
  ml_argument_never_consumes_following_trivia _ _ _ _ (by simp) _

/-- Being adjacent is not on its own a reason to return an Item.
In a no-stop context it must reach the later branch decisions. -/
theorem adjacent_insideArgument_reaches_later_checks {α : Type} (x : α) :
    selectEarly false false false .none [] x = .deeper x := rfl

end ArgumentHandoff663

#print axioms ArgumentHandoff663.ml_argument_never_consumes_following_trivia
#print axioms ArgumentHandoff663.nested_argument_returns_the_final_linefeed
#print axioms ArgumentHandoff663.adjacent_insideArgument_reaches_later_checks
