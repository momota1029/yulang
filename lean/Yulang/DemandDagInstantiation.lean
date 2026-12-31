import Yulang.DemandDagGenerate

/-!
# Instantiating stored producers

The graph stores a producer at every register. Reading an earlier
register therefore preserves positive polarity, starting at the inputs
and proceeding in allocation order. The guard remains a conjunction
of demands after its internal references have been discharged.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {k d : Nat} {K Op : Type}
local notation "C" => Comp (model d K)
local notation "X" => Fin k ⊕ Nat

structure DirectedGraph (g : Graph k d K) : Prop where
  root : Producer g.port.out
  stored : ∀ i t, g.arena.lookup i = some t → Producer t.out
  guard : AllOf DemandSide g.guard

variable {s : Op → Signature (model d K) K} {ctx : Locals (Comp (model d K))}
  {x : Expr Op K (Fin d)} {a : Arena k d K} {p : Form (Fin k ⊕ Nat) d K}
  {g : Graph k d K} {v : (Fin k ⊕ Nat) → Comp (model d K)}

theorem Producer.read_positive {n : Nat} {o : Output X d K} (prod : Producer o)
    (early : EarlierOut n o) (h : ∀ i, Positive (inputs v i))
    (prev : ∀ j < n, Positive (v (.inr j))) : Polar true (o.read v) := by
  induction o with
  | known => exact prod
  | slot i =>
    cases i with
    | inl i => exact h i
    | inr j => exact prev j early
  | pair _ _ l r => exact ⟨l prod.1 early.1, r prod.2 early.2⟩
  | tag _ _ ih => exact ih prod early
  | join _ _ l r => exact ⟨rfl, l prod.1 early.1, r prod.2 early.2⟩

variable [DecidableEq K]

theorem pack_direction (hc : PositiveContext ctx) (hs : Signatures s x)
    (hit : build s (start k ctx) .empty x = some (a, p))
    (done : pack a p = some g) : DirectedGraph g := by
  obtain ⟨out, guard, stored⟩ := build_direction hc hs hit
  obtain ⟨⟨guard', seen, work⟩, walked, eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  exact ⟨out, stored, discharge_demands guard walked⟩

/-- No constraint is placed on unused register numbers at or above
the arena size. Only the stored cells participate in the induction. -/
theorem Arena.Fits.positive (fits : a.Fits v) (valid : a.Valid)
    (scope : ∀ i t, a.lookup i = some t → Earlier i t)
    (stored : ∀ i t, a.lookup i = some t → Producer t.out)
    (h : ∀ i, Positive (inputs v i)) (i : Nat) (hi : i < a.size) :
    Positive (v (.inr i)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨port, found⟩ := valid.dense i hi
    rw [fits i port found]
    exact (stored i port found).read_positive (scope i port found).1 h
      (fun j lt => ih j lt (Nat.lt_trans lt hi))

theorem DirectedGraph.positive (dir : DirectedGraph g) (ok : Represents s ctx x g)
    (fits : g.arena.Fits v) (h : ∀ i, Positive (inputs v i)) :
    Positive (g.port.read v) :=
  dir.root.read_positive ok.root.1 h (fits.positive ok.valid ok.earlier dir.stored h)

/-- Every vector of positive inputs extends to an assignment with
a positive result, even before testing the guard. -/
theorem DirectedGraph.instantiate (dir : DirectedGraph g) (ok : Represents s ctx x g)
    (w : Fin k → C) (h : ∀ i, Positive (w i)) :
    ∃ v, g.arena.Fits v ∧ inputs v = w ∧ Positive (g.port.read v) := by
  obtain ⟨v, fits, eq⟩ := ok.valid.total w
  change inputs v = w at eq
  exact ⟨v, fits, eq, dir.positive ok fits (eq.symm ▸ h)⟩

end Yulang.Demand.Interface.Dag
