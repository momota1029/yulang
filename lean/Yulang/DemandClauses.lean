import Yulang.DemandLocal
import Yulang.DemandHandler

/-! Derive the action budget from the demands of both handler clauses.
The caller has already closed the payload under the operation signature. -/
namespace Yulang.Demand.Plan

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

private def choices : InputChoice (Plan C) :=
  ⟨.no, fun l r => .fork fun b => if b then l () else r ()⟩

def atHandler (sig : Signature M K) (r : Directed.Row d K)
    (action : C → Plan C) (ret arm : Plan C) : Plan C :=
  ret.bindUses fun returns =>
    arm.bindUses fun resumes => foldInputs choices sig r returns resumes action

omit [DecidableEq K] in
private theorem paths {E : Env C} (p : Plan C) (k : List C → Plan C) :
    Holds E (p.bindUses k) ↔ ∃ t, p.erase.accept (· = t) ∧
      Covers E (outer t) ∧ Holds E (k (localDemands t)) :=
  (bindUses_iff ..).trans (sat_plug ..)

variable {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {x y n : Expr Op K (Fin d)} {op : Op} {c : Comp (model d K)}

theorem atHandler_iff {action : C → Plan C} {ret arm : Plan C}
    (hx : ∀ i, Holds (BindingLookup M V s Γ) (action i) ↔ Typing M V s Γ x i)
    (hy : ∀ a, Holds (BindingLookup M V s (.mono a :: Γ)) ret ↔
      Typing M V s (.mono a :: Γ) y c)
    (hn : ∀ a, Holds (BindingLookup M V s (.mono a :: Γ)) arm ↔
      Typing M V s (.mono (Comp.pure M (s op).input) :: .mono a :: Γ) n c) :
    Holds (BindingLookup M V s Γ) (atHandler (s op) c.2 action ret arm) ↔
      Typing M V s Γ (.handler op x y n) c := by
  let E := BindingLookup M V s Γ
  have up {i j : C} (hi : Holds E (action i)) (le : Comp.le M i j) : Holds E (action j) :=
    (hx j).mpr (widen ((hx i).mp hi) le)
  have sub (p : Plan C) (a : C) :
      Holds (BindingLookup M V s (.mono a :: Γ)) p ↔
      ∃ t, p.erase.accept (· = t) ∧ Covers E (outer t) ∧
        ∀ z ∈ localDemands t, Comp.le M a z := by
    rw [Holds, lookup_push, sat_push]
    simp only [BindingTyping.mono_iff, E]
  have exactInput (r u : Trace C) :=
    foldInputs_exact choices (Holds E) (fun h => h)
      (fun l r => by simp [choices]) (s op) c.2 (localDemands r) (localDemands u) action up
  unfold atHandler
  rw [paths, handler_iff]
  constructor
  · rintro ⟨r, hr, cr, rest⟩
    obtain ⟨u, hu, cu, input⟩ := (paths ..).mp rest
    obtain ⟨i, tx, dr, du, row⟩ := (exactInput r u).mp input
    exact ⟨i, (hx i).mp tx, (hy _).mp ((sub ..).mpr ⟨r, hr, cr, dr⟩),
      (hn _).mp ((sub ..).mpr ⟨u, hu, cu, du⟩), row⟩
  · rintro ⟨i, tx, ty, tn, row⟩
    obtain ⟨r, hr, cr, dr⟩ := (sub ..).mp ((hy _).mpr ty)
    obtain ⟨u, hu, cu, du⟩ := (sub ..).mp ((hn _).mpr tn)
    exact ⟨r, hr, cr, (paths ..).mpr ⟨u, hu, cu,
      (exactInput r u).mpr ⟨i, (hx i).mpr tx, dr, du, row⟩⟩⟩

end Yulang.Demand.Plan
