import Yulang.DemandDagWalk
import Yulang.DemandDagSeen
import Yulang.DemandForm

/-!
# Eliminating register tests under a consistent assignment

Only a missing upper test consumes one level of fuel. Record its
assumption after walking the defining port, so a recursive demand
cannot justify itself. The returned work counts such expansions,
including both sides of each alternative.
-/

namespace Yulang.Demand.Interface.Dag

open Inference (Comp)
open SignedStructural

variable {d : Nat} {K ι : Type}
local notation "C" => Comp (model d K)
local notation "P" => Port (ι ⊕ Nat) d K
local notation "A" => Test (ι ⊕ Nat) d K
local notation "B" => Test ι d K
local notation "R" => Option (Circuit B × Seen d K × Nat)

def Need.atReg (i : Nat) : Need d K → A
  | .value t => .value (.inr i) t
  | .row r => .row (.inr i) r

theorem Need.atReg_iff (v : ι ⊕ Nat → C) (i : Nat) (x : Need d K) :
    Test.Holds v (x.atReg i) ↔ Need.Holds (v (.inr i)) x := by
  cases x <;> exact Iff.rfl

variable [DecidableEq K]

def Need.project (x : Need d K) (p : P) : Circuit A :=
  match x with
  | .value t => p.out.test t
  | .row r => p.fx.test r

theorem Need.project_iff (v : ι ⊕ Nat → C) (x : Need d K) (p : P) :
    (x.project p).Holds (Test.Holds v) ↔ Need.Holds (p.read v) x := by
  cases x with
  | value t => exact Output.test_iff v p.out t
  | row r => exact Footprint.test_iff v p.fx r

def visit (miss : Nat → Need d K → Seen d K → R)
    (i : Nat) (x : Need d K) (s : Seen d K) : R :=
  if s.has i x then some (.yes, s, 0) else miss i x s

def route (miss : Nat → Need d K → Seen d K → R) : A → Seen d K → R
  | .lo (.inl i) c, s => some (.atom (.lo i c), s, 0)
  | .value (.inl i) t, s => some (.atom (.value i t), s, 0)
  | .row (.inl i) r, s => some (.atom (.row i r), s, 0)
  | .lo (.inr _) _, _ => none
  | .value (.inr i) t, s => visit miss i (.value t) s
  | .row (.inr i) r, s => visit miss i (.row r) s

def step (lookup : Nat → Option P) : Nat → A → Seen d K → R
  | 0 => route fun _ _ _ => none
  | fuel + 1 => route fun i x s => do
    let p ← lookup i
    let (r, u, n) ← walk (step lookup fuel) (x.project p) s
    return (r, u.add i x, n + 1)

def discharge (lookup : Nat → Option P) (fuel : Nat) (q : Circuit A) : R :=
  walk (step lookup fuel) q Seen.empty


variable {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}
  {v : ι ⊕ Nat → Comp (model d K)}

local notation:max "Valid " v:arg => Correct (Test.Holds v)
  (Test.Holds (fun i => v (Sum.inl i))) (Seen.Holds (fun i => v (Sum.inr i)))

theorem visit_correct {miss : Nat → Need d K → Seen d K → R}
    (spec : ∀ i x s, Valid v (.atom (Need.atReg i x)) s (miss i x s))
    (i : Nat) (x : Need d K) (s : Seen d K) :
    Valid v (.atom (x.atReg i)) s (visit miss i x s) := by
  unfold visit
  split
  · rename_i hit
    intro q t n found hs
    cases found
    exact ⟨⟨fun _ => (Need.atReg_iff v i x).mpr (Seen.get hs hit), fun _ => trivial⟩,
      fun _ => hs⟩
  · exact spec i x s

theorem route_correct {miss : Nat → Need d K → Seen d K → R}
    (spec : ∀ i x s, Valid v (.atom (Need.atReg i x)) s (miss i x s))
    (a : A) (s : Seen d K) : Valid v (.atom a) s (route miss a s) := by
  cases a with
  | lo i c =>
    cases i with
    | inl i =>
      intro q t n found hs
      cases found
      exact ⟨Iff.rfl, fun _ => hs⟩
    | inr i => intro q t n found; cases found
  | value i t =>
    cases i with
    | inl i =>
      intro q u n found hs
      cases found
      exact ⟨Iff.rfl, fun _ => hs⟩
    | inr i => exact visit_correct spec i (.value t) s
  | row i r =>
    cases i with
    | inl i =>
      intro q t n found hs
      cases found
      exact ⟨Iff.rfl, fun _ => hs⟩
    | inr i => exact visit_correct spec i (.row r) s

theorem step_correct (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v)
    (fuel : Nat) (a : A) (s : Seen d K) :
    Valid v (.atom a) s (step lookup fuel a s) := by
  induction fuel generalizing a s with
  | zero =>
    rw [step]
    apply route_correct
    intro i x s q t n found
    cases found
  | succ fuel ih =>
    rw [step]
    apply route_correct
    intro i x s q t n found hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨p, hp, r, u, m, hr, rfl, rfl, rfl⟩ := found
    obtain ⟨equiv, valid⟩ := walk_correct _ _ _ _ ih _ _ _ _ _ hr hs
    have eqv := equiv.trans ((Need.project_iff v x p).trans
      (show Need.Holds (p.read v) x ↔ Need.Holds (v (.inr i)) x by rw [fits i p hp]))
    exact ⟨eqv.trans (Need.atReg_iff v i x).symm, fun h =>
      (Seen.add_iff _ _ _ _).mpr ⟨valid h, eqv.mp h⟩⟩

theorem discharge_iff {fuel : Nat} {q : Circuit A} {r : Circuit B} {s : Seen d K} {n : Nat}
    (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v)
    (found : discharge lookup fuel q = some (r, s, n)) :
    r.Holds (Test.Holds (fun i => v (.inl i))) ↔ q.Holds (Test.Holds v) :=
  (walk_correct _ _ _ _ (step_correct fits fuel) q _ _ _ _ found (Seen.empty_holds _)).1

end Yulang.Demand.Interface.Dag
