import Yulang.DemandBinder
import Yulang.DemandShape

/-!
# Introduction rules with and without a matching target

Use a matching constructor directly. When the target has a different
shape (including unions and intersections), retain the existential
choices. The lambda case derives narrowing from the open body query.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "T" => Ty d K

def pickTy (f : T → Query C) : Query C := pick fun a => f a.1

@[simp] theorem sat_pickTy {E : Env C} (f : T → Query C) :
    Sat E (pickTy f) ↔ ∃ t, Sat E (f t) := by
  rw [pickTy, sat_pick]
  exact ⟨fun ⟨a, h⟩ => ⟨a.1, h⟩, fun ⟨t, h⟩ => ⟨(t, []), h⟩⟩

variable [DecidableEq K]

def lambda (body : C → Query C) (t : T) (ε : Directed.Row d K) : Query C :=
  match t with
  | .arrow a r b u => close (a, r) (body (b, u))
  | _ => pick fun a => pick fun b =>
      both (close a (body b)) (test (checkComp (Comp.pure M (Comp.arrow M a b)) (t, ε)))

def product (x y : C → Query C) (t : T) (ε : Directed.Row d K) : Query C :=
  match t with
  | .pair a b => both (x (a, ε)) (y (b, ε))
  | _ => pickTy fun a => pickTy fun b =>
      both (x (a, ε)) (both (y (b, ε)) (test (checkSigned (.pair a b) t)))

def tagged (l : Nat) (x : C → Query C) (t : T) (ε : Directed.Row d K) : Query C :=
  match t with
  | .variant j a => both (test (decide (l = j))) (x (a, ε))
  | _ => pickTy fun a => both (x (a, ε)) (test (checkSigned (.variant l a) t))

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {x y : Expr Op K (Fin d)} {p q : Comp (model d K) → Query (Comp (model d K))} (t : Ty d K) (ε : Directed.Row d K)

theorem sat_lambda
    (ih : ∀ Γ c, Sat (BindingLookup M V s Γ) (p c) ↔ Typing M V s Γ x c) :
    Sat (BindingLookup M V s Γ) (lambda p t ε) ↔ Typing M V s Γ (.lam x) (t, ε) := by
  unfold lambda
  split
  · rename_i a r b u
    rw [sat_close, ih]
    symm
    apply direct_lam (a := (a, r)) (b := (b, u))
    intro i j le h
    exact (ih _ _).mp (narrow_close le ((ih _ _).mpr h))
  · simp only [sat_pick, sat_both, sat_close, ih, sat_test, checkComp_iff, Typing.lam_iff]

theorem sat_product
    (ix : ∀ c, Sat (BindingLookup M V s Γ) (p c) ↔ Typing M V s Γ x c)
    (iy : ∀ c, Sat (BindingLookup M V s Γ) (q c) ↔ Typing M V s Γ y c) :
    Sat (BindingLookup M V s Γ) (product p q t ε) ↔ Typing M V s Γ (.pair x y) (t, ε) := by
  unfold product
  split
  · rw [sat_both, ix, iy, direct_pair]
  · rw [pair_iff]
    simp only [sat_pickTy, sat_both, ix, iy, sat_test, checkSigned_exact]

theorem sat_tagged (l : Nat)
    (ix : ∀ c, Sat (BindingLookup M V s Γ) (p c) ↔ Typing M V s Γ x c) :
    Sat (BindingLookup M V s Γ) (tagged l p t ε) ↔ Typing M V s Γ (.variant l x) (t, ε) := by
  unfold tagged
  split
  · rw [sat_both, sat_test, decide_eq_true_eq, ix, direct_variant]
  · rw [variant_iff]
    simp only [sat_pickTy, sat_both, ix, sat_test, checkSigned_exact]

end Yulang.Demand
