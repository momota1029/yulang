import Yulang.DemandDagPin

/-!
# Projecting a pair through a shared result

A projection looks through at most one cell. Its selected coordinate
must already be a leaf. The guard and effects come from evaluating the
whole operand, including any work in its discarded component.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison)

variable {d k : Nat} {K Op : Type}
local notation "M" => model d K
local notation "E" => Expr Op K (Fin d)
local notation "O" => Output (Fin k ⊕ Nat) d K
local notation "F" => Form (Fin k ⊕ Nat) d K
local notation "G" => Arena k d K

def projectExpr (first : Bool) (x : E) : E :=
  if first then Expr.fst x else Expr.snd x

def pairOutputs (a : G) : O → Option (O × O)
  | .known (.pair l r) => some (.known l, .known r)
  | .slot (.inr i) =>
    match a.lookup i with
    | some ⟨.pair l r, _⟩ => some (l, r)
    | _ => none
  | _ => none

def select (a : G) (first : Bool) (p : F) : Option F := do
  let lr ← pairOutputs a p.port.out
  let port : Port (Fin k ⊕ Nat) d K := ⟨if first then lr.1 else lr.2, p.port.fx⟩
  if port.leaf then some ⟨port, p.guard⟩ else none

variable {a : Arena k d K} {first : Bool} {p q : Form (Fin k ⊕ Nat) d K}
  {o : Output (Fin k ⊕ Nat) d K} {lr : Output (Fin k ⊕ Nat) d K × Output (Fin k ⊕ Nat) d K}

theorem selected (hit : select a first p = some q) :
    ∃ lr, pairOutputs a p.port.out = some lr ∧
      q = ⟨⟨if first then lr.1 else lr.2, p.port.fx⟩, p.guard⟩ ∧ q.port.leaf = true := by
  obtain ⟨lr, get, found⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨lr, get, ?_⟩
  dsimp only at found
  generalize hp : (if first = true then lr.1 else lr.2) = chosen at found ⊢
  split at found
  · rename_i ok
    cases found
    exact ⟨rfl, ok⟩
  · contradiction

theorem select_leaf (hit : select a first p = some q) : q.port.leaf = true := by
  obtain ⟨_, _, _, leaf⟩ := selected hit
  exact leaf

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))} {x : Expr Op K (Fin d)}
  {v w : (Fin k ⊕ Nat) → Comp (model d K)}

private theorem pairOutputs_closed (ha : a.Valid) (get : pairOutputs a o = some lr)
    (e : Agree a.size v w) :
    lr.1.read v = lr.1.read w ∧ lr.2.read v = lr.2.read w := by
  unfold pairOutputs at get
  split at get <;> try contradiction
  · cases get
    exact ⟨rfl, rfl⟩
  · rename_i i
    split at get <;> try contradiction
    rename_i l r fx found
    cases get
    obtain ⟨lt, closed⟩ := ha.before i _ found
    have pair : Ty.pair (l.read v) (r.read v) = Ty.pair (l.read w) (r.read w) :=
      closed.out (e.weaken (Nat.le_of_lt lt))
    exact StructuralBase.Ty.pair.inj pair

theorem select_stable (ha : a.Valid) (hp : Stable a.size p) (hit : select a first p = some q) :
    Stable a.size q := by
  obtain ⟨lr, get, rfl, _⟩ := selected hit
  refine ⟨fun v w e => Prod.ext ?_ (hp.1.fx e), hp.2⟩
  obtain ⟨left, right⟩ := pairOutputs_closed ha get e
  cases first
  · exact right
  · exact left

private theorem pairOutputs_read (fits : a.Fits v) (get : pairOutputs a o = some lr) :
    o.read v = .pair (lr.1.read v) (lr.2.read v) := by
  unfold pairOutputs at get
  split at get <;> try contradiction
  · cases get
    rfl
  · rename_i i
    split at get <;> try contradiction
    rename_i l r fx found
    cases get
    exact congrArg Prod.fst (fits i _ found)

omit [DecidableEq K] in
private theorem pair_le {l r u t : Ty d K} :
    Subtype (.pair l r) (.pair u t) ↔ Subtype l u ∧ Subtype r t := by
  refine ⟨fun h => ?_, fun ⟨x, y⟩ => .pair x y⟩
  have trans {a b c : Directed.Row d K} (ab : RowLe a b) (bc : RowLe b c) :
      RowLe a c := fun o h => bc o (ab o h)
  cases Comparison.complete (leRow := @RowLe d K) trans h with
  | refl => exact ⟨.refl _, .refl _⟩
  | pair left right => exact ⟨left.sound, right.sound⟩
  | record shape => cases shape

theorem select_exact (fits : a.Fits v) (hx : Exact s Γ v x p)
    (hit : select a first p = some q) : Exact s Γ v (projectExpr first x) q := by
  obtain ⟨lr, get, rfl, _⟩ := selected hit
  have shape := pairOutputs_read fits get
  intro c
  cases first
  · erw [projectExpr, ite_eq_right (by decide), snd_iff, hx, le_iff, le_iff, shape, pair_le,
      and_iff_right (StructuralBase.Subtype.top (leRow := @RowLe d K) _)]
    rfl
  · erw [projectExpr, ite_eq_left rfl, fst_iff, hx, le_iff, le_iff, shape, pair_le,
      and_iff_left (StructuralBase.Subtype.top (leRow := @RowLe d K) _)]
    rfl

end Yulang.Demand.Interface.Dag
