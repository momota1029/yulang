import Yulang.DemandDagDirection

/-!
# Demand polarity through projection and register expansion

A negative requirement generates only upper tests with negative value
targets. Every register can therefore be expanded using the same
invariant, independently of how the defining ports were obtained.
-/

namespace Yulang.Demand.Interface.Dag

open SignedStructural
open Inference (Comp)

variable {d : Nat} {K ι : Type}
local notation "T" => Ty d K
local notation "C" => Comp (model d K)
local notation "A" => Test (ι ⊕ Nat) d K
local notation "B" => Test ι d K
local notation "R" => Option (Circuit B × Seen d K × Nat)

theorem walk_allOf {α β σ : Type} {f : α → Prop} {g : β → Prop}
    {step : α → σ → Option (Circuit β × σ × Nat)}
    (ok : ∀ a s r t n, f a → step a s = some (r, t, n) → AllOf g r)
    {q : Circuit α} {r : Circuit β} {s t : σ} {n : Nat}
    (h : AllOf f q) (hit : walk step q s = some (r, t, n)) : AllOf g r := by
  induction q generalizing r s t n with
  | yes | no => cases hit; trivial
  | atom a => exact ok _ _ _ _ _ h hit
  | either => exact False.elim h
  | both p q l r =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨a, u, na, ha, b, v, nb, hb, rfl, rfl, rfl⟩ := hit
    exact (l h.1 ha).conj (r h.2 hb)

variable [DecidableEq K]

theorem out_demands (o : Output ι d K) {t : T} (h : Polar false t) :
    AllOf DemandSide (o.test t) := by
  induction o generalizing t with
  | known s =>
    have check (u : T) : AllOf (DemandSide (ι := ι) (d := d) (K := K))
        (if StructuralDecisions.checkSigned s u then .yes else .no) := by
      split <;> trivial
    cases t with
    | top => trivial
    | _ => exact check _
  | slot i =>
    cases t with
    | top => trivial
    | _ => exact h
  | join p q l r =>
    have both := (l h).conj (r h)
    cases t with
    | top => trivial
    | _ => exact both
  | pair p q l r =>
    induction t with
    | union => exact False.elim (Bool.false_ne_true h.1)
    | inter _ _ x y => exact (x h.2.1).conj (y h.2.2)
    | pair => exact (l h.1).conj (r h.2)
    | _ => trivial
  | tag l p ih =>
    induction t with
    | union => exact False.elim (Bool.false_ne_true h.1)
    | inter _ _ x y => exact (x h.2.1).conj (y h.2.2)
    | variant j a =>
      change AllOf DemandSide (if l = j then p.test a else .no)
      split
      · exact ih h
      · trivial
    | _ => trivial

theorem fx_demands (fx : Footprint ι d K) (r : Directed.Row d K) :
    AllOf DemandSide (fx.test r) := by
  induction fx generalizing r with
  | known => rw [Footprint.test]; split <;> trivial
  | slot => trivial
  | join _ _ l k => exact ⟨l r, k r⟩
  | wrap _ _ ih | mask _ _ ih => rw [Footprint.test]; exact ih _

theorem port_demands (p : Port ι d K) {c : C} (h : Negative c) :
    AllOf DemandSide (p.test c) :=
  (out_demands p.out h).conj (fx_demands p.fx c.2)

private theorem route_demands {miss : Nat → Need d K → Seen d K → R}
    (ok : ∀ i x s r t n, DemandSide (Need.atReg (ι := ι) i x) →
      miss i x s = some (r, t, n) → AllOf DemandSide r)
    (a : A) (s : Seen d K) (r : Circuit B) (t : Seen d K) (n : Nat)
    (h : DemandSide a) (hit : route miss a s = some (r, t, n)) :
    AllOf DemandSide r := by
  have reg (i : Nat) (x : Need d K) (hx : DemandSide (x.atReg (ι := ι) i))
      (found : visit miss i x s = some (r, t, n)) : AllOf DemandSide r := by
    unfold visit at found
    split at found
    · cases found; trivial
    · exact ok i x s r t n hx found
  cases a with
  | lo => exact False.elim h
  | value j y =>
    cases j with
    | inl => cases hit; exact h
    | inr i => exact reg i (.value y) h hit
  | row j y =>
    cases j with
    | inl => cases hit; trivial
    | inr i => exact reg i (.row y) h hit

variable {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}

theorem walk_demands {q : Circuit A} {r : Circuit B} {fuel n : Nat} {s t : Seen d K}
    (h : AllOf DemandSide q)
    (hit : walk (step lookup fuel) q s = some (r, t, n)) :
    AllOf DemandSide r := by
  induction fuel generalizing q r s t n with
  | zero =>
    rw [step] at hit
    refine walk_allOf (route_demands ?_) h hit
    intro i x s r t n hx found
    cases found
  | succ fuel ih =>
    rw [step] at hit
    refine walk_allOf (route_demands ?_) h hit
    intro i x s r t n hx found
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨p, _, out, u, m, got, rfl, rfl, rfl⟩ := found
    refine ih ?_ got
    cases x with
    | value y => exact out_demands p.out hx
    | row y => exact fx_demands p.fx y

theorem discharge_demands {q : Circuit A} {r : Circuit B} {fuel n : Nat} {s : Seen d K}
    (h : AllOf DemandSide q)
    (hit : discharge lookup fuel q = some (r, s, n)) : AllOf DemandSide r :=
  walk_demands h hit

end Yulang.Demand.Interface.Dag
