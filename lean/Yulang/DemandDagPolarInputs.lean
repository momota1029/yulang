import Yulang.DemandDagPolar
import Yulang.DemandDagMethod

/-!
# A polar conjunction needs no choice of input types

A negative arrow supplies a positive lower bound at its argument and a
negative requirement at its result. Intersections thread the same vector
of lower bounds. This is a property of the executable Summary.many route.
The outer circuit also has to be conjunctive: a choice of whole plans is
logically separate from a union inside a type.
-/

namespace Yulang.Demand.Interface.Dag

open SignedStructural
open Inference (Comp)

variable {α β : Type} {d k : Nat} {K : Type}
local notation "C" => Comp (model d K)
local notation "A" => Vector (Option C) k
local notation "G" => Spine.Goal k C

def AllOf (f : α → Prop) : Circuit α → Prop
  | .yes | .no => True
  | .atom x => f x
  | .both p q => AllOf f p ∧ AllOf f q
  | .either _ _ => False

theorem AllOf.subst {f : α → Prop} {g : β → Prop} {p : Circuit α} {r : α → Circuit β}
    (hp : AllOf f p) (ok : ∀ a, f a → AllOf g (r a)) : AllOf g (p.subst r) := by
  induction p with
  | yes | no => trivial
  | atom a => exact ok a hp
  | both p q l r => exact ⟨l hp.1, r hp.2⟩
  | either => exact False.elim hp

theorem AllOf.conj {f : α → Prop} {p q : Circuit α}
    (hp : AllOf f p) (hq : AllOf f q) : AllOf f (p.conj q) := by
  unfold Circuit.conj
  split
  · trivial
  · trivial
  · exact hq
  · exact hp
  · exact ⟨hp,hq⟩

def Positive (a : C) := Polar true a.1
def Negative (a : C) := Polar false a.1

def DirectedGoal : G → Prop
  | .inl (_,a) => Positive a
  | .inr c => Negative c

theorem polar_arrow {t : Ty d K} (h : Polar false t) :
    AllOf (fun u => Positive u.1 ∧ Negative u.2) (arrowCircuit t) := by
  induction t with
  | union => exact False.elim (Bool.false_ne_true h.1)
  | inter _ _ l r => exact ⟨l h.2.1, r h.2.2⟩
  | arrow => exact ⟨h.1, h.2⟩
  | _ => trivial

theorem polar_describe (n : Nat) (hn : n ≤ k) (t : C) (h : Negative t) :
    AllOf DirectedGoal (Spine.describe n hn t) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [Spine.describe]
    apply (polar_arrow h).subst
    exact fun _ h => ⟨h.1, ih _ _ h.2⟩

namespace Inputs

private def PositiveAt (a : A) := ∀ i, Positive (read a i)

private theorem push_positive {a : A} (h : PositiveAt a) (i : Fin k) {x : C}
    (pos : Positive x) : PositiveAt (push a i x) := by
  intro j
  by_cases eq : i = j
  · subst j
    have old := h i
    simp only [read, push, Vector.getElem_set_self, Option.getD_some]
    unfold read at old
    cases atI : a[i.val] with
    | none => exact pos
    | some y =>
      rw [atI] at old
      exact ⟨rfl, pos, old⟩
  · simpa [read, push, Fin.val_inj, eq] using h j

private theorem run_polar {a : A} {p : Circuit G} (hp : AllOf DirectedGoal p)
    (ha : PositiveAt a) : ∃ w q, run p a = some (w,q) ∧ PositiveAt w ∧ AllOf Negative q := by
  induction p generalizing a with
  | yes | no => exact ⟨_, _, rfl, ha, trivial⟩
  | either => exact False.elim hp
  | atom x =>
    rcases x with ⟨i, b⟩ | t
    · exact ⟨_, _, rfl, push_positive ha i hp, trivial⟩
    · exact ⟨_, _, rfl, ha, hp⟩
  | both p q l r =>
    obtain ⟨u, t, hl, hu, ht⟩ := l hp.1 ha
    obtain ⟨v, w, hr, hv, hw⟩ := r hp.2 hu
    exact ⟨v, t.conj w, by rw [run, hl]; simp [hr], hv, ht.conj hw⟩

end Inputs

theorem collect_polar {p : Circuit G} (h : AllOf DirectedGoal p) :
    ∃ w q, collect p = some (w,q) ∧ (∀ i, Positive (w i)) ∧ AllOf Negative q := by
  have init : Inputs.PositiveAt (Vector.replicate k (none : Option C)) := by
    intro i
    simp [Inputs.read, Positive, Polar]
  obtain ⟨u, t, found, pos, neg⟩ := Inputs.run_polar h init
  exact ⟨Inputs.read u, t, by simp [collect, found], pos, neg⟩

theorem Graph.choose_polar [DecidableEq K] (g : Graph k d K) {p : Circuit G}
    (h : AllOf DirectedGoal p) :
    ∃ w q, (∀ i, Positive (w i)) ∧ AllOf Negative q ∧
      collect p = some (w,q) ∧ ∀ cap, g.choose cap p = g.fixed w q := by
  obtain ⟨w,q,get,pos,neg⟩ := collect_polar h
  refine ⟨w, q, pos, neg, get, fun cap => ?_⟩
  have joint : g.joint cap p = g.fixed w q := by rw [joint, get]
  cases p with
  | either => exact False.elim h
  | _ => exact joint

open RecursiveEffects in
theorem Summary.many_polar {Op : Type} [DecidableEq K] {s : Op → Signature (model d K) K}
    {e : Expr Op K (Fin d)} {ctx : Locals C} (f : Summary s e ctx)
    {p : Circuit C} (h : AllOf Negative p) :
    ∃ w q, (∀ i, Positive (w i)) ∧ AllOf Negative q ∧
      ∀ cap, f.many cap p = f.graph.fixed w q := by
  obtain ⟨w, q, pos, neg, _, route⟩ := f.graph.choose_polar
    (h.subst (polar_describe f.arity (Nat.le_refl _)))
  exact ⟨w, q, pos, neg, route⟩

end Yulang.Demand.Interface.Dag
