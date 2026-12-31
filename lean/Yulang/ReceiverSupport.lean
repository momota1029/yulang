import Yulang.ShapeEnvelope
import Yulang.SuppliedMethods

/-!
# Evidence for the first selection wave

Group value ports by their constructor equations. Mark every colour
where a lower bound could start, and every target colour of an edge
outside these equations. Even an unmaterialized argument of a negative
arrow is in the colour of the corresponding argument. No positive
receiver fact follows from colour equality alone.
-/
namespace Yulang.UnifiedInference.ReceiverSupport

open ShapeEnvelope SuppliedMethods

variable {P K H C : Type} {s : System P K H} (m : Model s C)

/-- Unmodelled incoming transfers can start an arbitrary observation
at their targets. Direction inside a colour does not affect absence. -/
inductive Available (s : System P K H) (mark : P → Prop) : P → Prop where
  | seed {x} : mark x → Available s mark x
  | pass {x y} {keep : P → P → Prop} : Available s mark x →
      Same s keep x y → Available s mark y

theorem clean {mark : P → Prop} {x : P}
    (clear : ∀ y, m.colour y = m.colour x → ¬mark y) :
    ¬Available s mark x := by
  intro a
  induction a with
  | seed h => exact clear _ rfl h
  | pass _ eq ih => exact ih (fun y he => clear y (he.trans (same m eq)))

/-- An observer either uses a source of evidence or sees the unbound
receiver. 'empty' describes the preliminary solve, not specialization. -/
theorem fallback {mark : P → Prop} {x : P} {observed : Receiver}
    (clear : ∀ y, m.colour y = m.colour x → ¬mark y)
    (covers : observed ≠ .atomic false none → Available s mark x) :
    Extends .empty observed := by
  by_cases h : observed = .atomic false none
  · rw [h]; trivial
  · exact False.elim (clean m clear (covers h))

/-- A pending inequality is an actual materialization event at both
endpoints. An arrow exposes its two inequalities in opposite directions.
The inequalities with equal endpoints are omitted. -/
structure Arrows (P : Type) where
  initial : P → P → Prop
  written : P → P → P → Prop

inductive Sent (a : Arrows P) : P → P → Prop where
  | initial {x y} : a.initial x y → Sent a x y
  | input {x y i j r t} : Sent a x y → a.written x i r → a.written y j t →
      i ≠ j → Sent a j i
  | output {x y i j r t} : Sent a x y → a.written x i r → a.written y j t →
      r ≠ t → Sent a r t

structure Executes (a : Arrows P) (e : P → P → Prop) : Prop where
  starts : ∀ {x y}, a.initial x y → e x y
  decompose : ∀ {x y i j r t}, e x y → a.written x i r → a.written y j t →
    (i ≠ j → e j i) ∧ (r ≠ t → e r t)

variable {a : Arrows P} {e : P → P → Prop}

theorem sent (ok : Executes a e) {x y} (h : Sent a x y) : e x y := by
  induction h with
  | initial h => exact ok.starts h
  | input _ l r ne ih => exact (ok.decompose ih l r).1 ne
  | output _ l r ne ih => exact (ok.decompose ih l r).2 ne

theorem sequence (ok : Executes a e) (read : P → Receiver) (list : H)
    (align : ∀ x y, e x y → m.head (m.colour x) = list →
      read x = .sequence ∧ read y = .sequence)
    {x y} (h : Sent a x y) (fixed : m.head (m.colour x) = list) :
    Extends .sequence (read x) ∧ Extends .sequence (read y) := by
  obtain ⟨l,r⟩ := align _ _ (sent ok h) fixed
  rw [l, r]
  exact ⟨trivial, trivial⟩

/-- When every suspended field read is open, none can make progress
in that wave. The fallback adds precisely the original ordered edges. -/
theorem stalled {S M : Type} (lookup : S → Option M)
    (xs : List S) (missing : ∀ x ∈ xs, lookup x = none) :
    xs.filterMap lookup = [] ∧ xs.filter (fun x => (lookup x).isNone) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y h => missing y (by simp [h]))
    simp [missing x (by simp), a, b]

end Yulang.UnifiedInference.ReceiverSupport
