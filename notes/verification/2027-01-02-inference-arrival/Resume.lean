import Std

/-!
One Boolean fact flows from sender to receiver. Vertex identities and
the meaning of the fact must be stable across the trace. This model
assumes a checked trace. It does not construct a worklist, decide when
to replay an edge or prove that a resumed computation reaches closure.
-/
namespace Yuami.Resume

variable {V : Type}

def Includes (facts known : V → Bool) : Prop :=
  ∀ i, known i = true → facts i = true

def ClosedAt (facts : V → Bool) (i j : V) : Prop :=
  facts i = true → facts j = true

structure Solution (edge : V → V → Prop) (seeds facts : V → Bool) : Prop where
  initial : Includes facts seeds
  closed : ∀ i j, edge i j → ClosedAt facts i j

/-- Only productive sends require an edge of the final graph. An idle
attempt records both endpoints without requiring that edge to survive. -/
inductive Trace (edge : V → V → Prop) (start : V → Bool) : (V → Bool) → Prop where
  | begin : Trace edge start start
  | idle {before} (i j : V) : Trace edge start before → Trace edge start before
  | send {before after i j} : Trace edge start before → edge i j →
      before i = true → before j = false →
      (∀ x, after x = true ↔ before x = true ∨ x = j) → Trace edge start after

variable {edge : V → V → Prop} {seeds start tentative facts : V → Bool}

theorem sound (trace : Trace edge start tentative)
    (solution : Solution edge seeds facts) (initial : Includes facts start) :
    Includes facts tentative := by
  induction trace with
  | begin => exact initial
  | idle _ _ _ ih => exact ih
  | send _ link sender _ update ih =>
    intro x known
    rcases (update x).mp known with old | rfl
    · exact ih x old
    · exact solution.closed _ _ link (ih _ sender)

/-- Keeping the original final seeds and additionally requiring all
tentative facts leaves exactly the same set of closed solutions. -/
theorem same_solutions (trace : Trace edge start tentative)
    (entailed : ∀ s, Solution edge seeds s → Includes s start) :
    Solution edge seeds facts ↔ Solution edge seeds facts ∧ Includes facts tentative :=
  ⟨fun h => ⟨h, sound trace h (entailed facts h)⟩, fun h => h.1⟩

theorem retained {before after : V → Bool} {i j : V}
    (old : ClosedAt before i j) (sender : after i = before i)
    (receiver : before j = true → after j = true) : ClosedAt after i j :=
  fun known => receiver (old (sender.symm.trans known))

#print axioms sound
#print axioms same_solutions
#print axioms retained
end Yuami.Resume
