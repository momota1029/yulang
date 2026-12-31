import Yulang.DemandWiden
import Yulang.StructuralDecisions

/-!
# Demand propagation through matching constructors

Invert cut-free structural comparisons before selecting intermediate types.
A lambda also requires the body to admit narrowing of its parameter. This
hypothesis is local to the body and its demanded result.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K

private theorem rowTrans {a b c : Directed.Row d K} (ab : RowLe a b) (bc : RowLe b c) :
    RowLe a c := fun o h => bc o (ab o h)

private theorem components {a b p q : Ty d K} (h : Subtype (.pair p q) (.pair a b)) :
    Subtype p a ∧ Subtype q b := by
  cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
  | refl => exact ⟨.refl _, .refl _⟩
  | pair left right => exact ⟨left.sound, right.sound⟩
  | record shape => cases shape

private theorem payload {a p : Ty d K} {l j : Nat}
    (h : Subtype (.variant l p) (.variant j a)) : l = j ∧ Subtype p a := by
  cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
  | refl => exact ⟨rfl, .refl _⟩
  | variant inner => exact ⟨rfl, inner.sound⟩
  | record shape => cases shape

private theorem arrowBounds {a b p q : Comp (model d K)}
    (h : Subtype (Comp.arrow M p q) (Comp.arrow M a b)) :
    Comp.le M a p ∧ Comp.le M q b := by
  obtain ⟨atp, ar⟩ := a
  obtain ⟨btp, br⟩ := b
  obtain ⟨ptp, pr⟩ := p
  obtain ⟨qtp, qr⟩ := q
  change Subtype (.arrow ptp pr qtp qr : Ty d K) (.arrow atp ar btp br) at h
  cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
  | refl => exact ⟨⟨.refl _, row_refl _⟩, .refl _, row_refl _⟩
  | arrow arg ra res rr => exact ⟨⟨arg.sound, ra⟩, res.sound, rr⟩
  | record shape => cases shape

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {x y : Expr Op K (Fin d)} {ε : Directed.Row d K}

theorem direct_pair {a b : Ty d K} :
    Typing M V s Γ (.pair x y) (.pair a b, ε) ↔
    Typing M V s Γ x (a, ε) ∧ Typing M V s Γ y (b, ε) := by
  rw [pair_iff]
  constructor
  · rintro ⟨p, q, hx, hy, h⟩
    obtain ⟨ha, hb⟩ := components h
    exact ⟨widen hx ⟨ha, row_refl _⟩, widen hy ⟨hb, row_refl _⟩⟩
  · rintro ⟨hx, hy⟩
    exact ⟨a, b, hx, hy, .refl _⟩

theorem direct_variant {l j : Nat} {a : Ty d K} :
    Typing M V s Γ (.variant l x) (.variant j a, ε) ↔
    l = j ∧ Typing M V s Γ x (a, ε) := by
  rw [variant_iff]
  constructor
  · rintro ⟨p, hx, h⟩
    obtain ⟨eq, ha⟩ := payload h
    exact ⟨eq, widen hx ⟨ha, row_refl _⟩⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨a, hx, .refl _⟩

theorem direct_lam {a b : Comp (model d K)}
    (narrow : ∀ {p q : Comp M}, Comp.le M p q →
      Typing M V s (.mono q :: Γ) x b → Typing M V s (.mono p :: Γ) x b) :
    Typing M V s Γ (.lam x) (Comp.arrow M a b, ε) ↔ Typing M V s (.mono a :: Γ) x b := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨p, q, hx, h⟩
    obtain ⟨ha, hb⟩ := arrowBounds (p := p) (q := q) (a := a) (b := b) h.1
    exact narrow ha (widen hx hb)
  · intro hx
    exact ⟨a, b, hx, .refl _, row_bottom _⟩

end Yulang.Demand
