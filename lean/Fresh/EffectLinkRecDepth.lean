import Fresh.EffectLinkRecProgram

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

/-! Depth is a bound on recursive evaluation. Raising the bound
    preserves every completed result, even before checking types. -/
def Extends {α : Type} (a b : Outcome α) := a = .timeout ∨ a = b

theorem Extends.bind {α β : Type} {x y : Outcome α} {f g : α → Outcome β}
    (h : Extends x y) (step : ∀ v, Extends (f v) (g v)) :
    Extends (x.bind f) (y.bind g) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  cases x with
  | timeout | stuck => exact .inr rfl
  | ok v => exact step v

theorem Action.more {p q : Runner} (h : ∀ i v, Extends (p i v) (q i v))
    (plan i t v a) :
    Extends (Action.run plan p i t v a) (Action.run plan q i t v a) := by
  cases a with
  | ret => exact .inr rfl
  | call j a =>
    rw [run,run]
    exact Extends.bind (.inr rfl) (h j)
  | dot j k x a =>
    rw [run,run]
    split
    · exact .inr rfl
    · exact Extends.bind (.inr rfl) fun w => (h j w).bind (h _)

theorem Definitions.more (ds : Definitions) (plan) {k l : Nat} (le : k ≤ l) (i v) :
    Extends (ds.eval plan k i v) (ds.eval plan l i v) := by
  induction k generalizing i v l with
  | zero => exact .inl rfl
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      rw [eval,eval]
      exact Extends.bind (.inr rfl) (Action.more (ih (Nat.le_of_succ_le_succ le)) _ _ _ _)

open Defaults
/-- Branches at a depth limit may be replaced by a longer tree.
    Reached requests, payloads and successful returns are fixed. -/
inductive Growth : Tree (Option Returned) → Tree (Option Returned) → Prop where
  | stop {t} : Growth (.done none) t
  | same {t} : Growth t t
  | ask {o i} {k l : Op.Reply o → Tree (Option Returned)} :
      (∀ x, Growth (k x) (l x)) → Growth (.request o i k) (.request o i l)

theorem Growth.bind {α} (t : Tree α) {f g : α → Tree (Option Returned)}
    (step : ∀ v, Growth (f v) (g v)) : Growth (t.bind f) (t.bind g) := by
  induction t with
  | fail => exact .same
  | done => exact step _
  | request _ _ _ ih => exact .ask ih

theorem Growth.handle {t u} (h : Growth t u) (arm : Joint.Arm) :
    Growth (arm.handle t) (arm.handle u) := by
  induction h with
  | stop => exact .stop
  | same => exact .same
  | @ask o i k l child ih =>
    by_cases eq : arm.op = o
    · subst o
      rw [arm.matches_op,arm.matches_op]
      exact child _
    · rw [arm.pass i k eq,arm.pass i l eq]
      exact .ask ih

theorem Growth.stack {t u} (h : Growth t u) (arms : List Joint.Arm) :
    Growth (Joint.handleAll t arms) (Joint.handleAll u arms) := by
  induction arms generalizing t u with
  | nil => exact h
  | cons arm _ ih => exact ih (h.handle arm)

theorem Growth.done {t v} (h : Growth (.done (some v)) t) : t = .done (some v) := by
  cases h
  rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
