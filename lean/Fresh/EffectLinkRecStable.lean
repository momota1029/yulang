import Fresh.EffectLinkRecDepth

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Defaults
theorem growth {p q : Nat → Value → Outcome Value}
    (h : ∀ i v, Extends (p i v) (q i v)) {fs} (b : Uses fs) (env e) :
    Growth (b.run p env e) (b.run q env e) := by
  induction b generalizing e with
  | result => exact .same
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih =>
    rw [Uses.run,Uses.run]
    exact Growth.bind _ fun _ => ih _
  | invoke x i arg b ih =>
    rw [Uses.run,Uses.run]
    refine Growth.bind _ fun v => ?_
    rcases h i v with eq|eq
    · rw [eq]
      exact .stop
    · rw [eq]
      cases q i v with
      | timeout | stuck => exact .same
      | ok => exact ih _

namespace Module
variable (e : Module)

theorem more (r) {k l : Nat} (le : k ≤ l) : Growth (e.run r k) (e.run r l) := by
  exact growth (p := e.defs.implementation r.group.plan k)
    (q := e.defs.implementation r.group.plan l)
    (fun _ _ => (e.defs.more _ le _ _).bind fun _ => .inr rfl) e.body _ _

theorem stable (r) (hs) {k l : Nat} {v} (le : k ≤ l)
    (done : Joint.handleAll (e.run r k) hs = .done (some v)) :
    Joint.handleAll (e.run r l) hs = .done (some v) := by
  have h := (e.more r le).stack hs
  rw [done] at h
  exact h.done

theorem unique {r s} (first : r ∈ e.infer) (second : s ∈ e.infer) (hs)
    {k l : Nat} {v w} (done : Joint.handleAll (e.run r k) hs = .done (some v))
    (other : Joint.handleAll (e.run s l) hs = .done (some w)) : v = w := by
  have a := e.stable _ _ (Nat.le_max_left k l) done
  have b := e.stable _ _ (Nat.le_max_right k l) other
  rw [e.same_run first second] at a
  exact Option.some.inj (Tree.done.inj (a.symm.trans b))

end Module

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
