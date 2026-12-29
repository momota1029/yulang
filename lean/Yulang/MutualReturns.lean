import Yulang.ReturnedLayouts

/-!
# Forwarding a result around mutually recursive calls (§3.4, §6.5)

A vertex is a call with its argument layouts already specialized.
`direct` lists possible producers, `next` transfers a result unchanged.
A return derivation is finite even when this graph has cycles. Its only
source of values is a producer. No termination assumption is made.

The result concerns PacketLayouts (scalar, pair, option, list). The
mapping from nominal fields to positions, enum tags, which calls forward
their results unchanged, and the representation of VM slots are inputs
or outside this model.
-/
namespace Yulang.MutualReturns

open PacketLayouts ReturnedLayouts

structure System (α : Type) where
  args : α → Nat → Layout
  direct : α → Plan → Prop
  next : α → α → Prop

variable {α : Type} (g : System α)

inductive Reach (i : α) : α → Prop
  | here : Reach i i
  | step {j k} : Reach i j → g.next j k → Reach i k

inductive Returns : α → Sample → Prop
  | value {i p s} : g.direct i p → emits (g.args i) p s → Returns i s
  | call {i j s} : g.next i j → Returns j s → Returns i s

def Admits (i : α) (t : Layout) :=
  ∀ j, Reach g i j → ∀ p, g.direct j p → plan (g.args j) p = some t

def Safe (i : α) (t : Layout) :=
  ∀ s, Returns g i s → fits s t = true

variable {g} {i j : α} {t : Layout}

theorem prepend {k} (edge : g.next i j) (path : Reach g j k) : Reach g i k := by
  induction path with
  | here => exact .step .here edge
  | step _ e h => exact .step h e

theorem back (path : Reach g i j) {s} (h : Returns g j s) : Returns g i s := by
  induction path with
  | here => exact h
  | step _ e ih => exact ih (.call e h)

theorem exact_iff : Admits g i t ↔ Safe g i t := by
  constructor
  · intro ok s ret
    induction ret with
    | value direct emitted =>
      exact (ReturnedLayouts.exact _ _ _).mp (ok _ .here _ direct) _ emitted
    | call edge _ ih =>
      apply ih
      intro k path
      exact ok k (prepend edge path)
  · intro ok k path p produces
    apply (ReturnedLayouts.exact _ _ _).mpr
    intro s emission
    exact ok s (back path (.value produces emission))

theorem reachable (path : Reach g i j) (ok : Admits g i t) : Admits g j t :=
  exact_iff.mpr (fun s ret => exact_iff.mp ok s (back path ret))

theorem cycle (there : Reach g i j) (rev : Reach g j i) :
    Admits g i t ↔ Admits g j t := ⟨reachable there, reachable rev⟩

theorem productive : (∃ s, Returns g i s) ↔ ∃ j, Reach g i j ∧ ∃ p, g.direct j p := by
  constructor
  · rintro ⟨s, ret⟩
    induction ret with
    | value direct _ => exact ⟨_, .here, _, direct⟩
    | call edge _ ih =>
      obtain ⟨k, path, witness⟩ := ih
      exact ⟨k, prepend edge path, witness⟩
  · rintro ⟨j, path, p, direct⟩
    obtain ⟨s, emitted⟩ := possible (g.args j) p
    exact ⟨s, back path (.value direct emitted)⟩

/-- An unproductive cycle alone does not fix a layout. One possible
return suffices for uniqueness because safety ranges over all returns. -/
theorem unique (live : ∃ s, Returns g i s) {u : Layout}
    (a : Safe g i t) (b : Safe g i u) : t = u := by
  obtain ⟨k, path, p, direct⟩ := productive.mp live
  exact Option.some.inj ((exact_iff.mpr a k path p direct).symm.trans
    (exact_iff.mpr b k path p direct))

theorem no_scalar (path : Reach g i j) {p q}
    (pair : g.direct j (.pair p q)) : ¬ Safe g i .leaf := by
  intro safe
  obtain ⟨x, hx⟩ := possible (g.args j) p
  obtain ⟨y, hy⟩ := possible (g.args j) q
  have h := safe _ (back path (.value pair (s := .pair x y) ⟨x, y, rfl, hx, hy⟩))
  simp [fits] at h

end Yulang.MutualReturns
