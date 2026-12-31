import Yulang.DemandScatter
import Yulang.DemandLocal

/-!
# Independent demands at a let

A value may read an effectful variable. Allow independent instances
when the ambient row is empty or construction itself is pure. A lambda
may still have arbitrary latent effects. In all other cases retain the
joint plan with the original value restriction.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {x e : Expr Op K (Fin d)} {a c : Comp (model d K)}

def pureIntro : Expr Op K (Fin d) → Bool
  | .lam _ | .lit _ | .emptyRecord => true
  | .pair x y | .record _ x y => pureIntro x && pureIntro y
  | .variant _ x => pureIntro x
  | _ => false

theorem pureIntro_sound (h : pureIntro x = true) (typed : Typing M V s Γ x a) :
    Typing M V s Γ x (Comp.pure M a.1) := by
  induction x generalizing a <;> simp [pureIntro] at h
  case lit => cases typed with | lit le => exact .lit ⟨le.1, row_refl _⟩
  case lam => cases typed with | lam body le => exact .lam body ⟨le.1, row_refl _⟩
  case emptyRecord => cases typed with | emptyRecord le => exact .emptyRecord ⟨le.1, row_refl _⟩
  case pair x y ix iy =>
    obtain ⟨u, v, hx, hy, le⟩ := pair_iff.mp typed
    exact pair_iff.mpr ⟨u, v, ix h.1 hx, iy h.2 hy, le⟩
  case record l x y ix iy =>
    obtain ⟨u, v, hx, hy, tail, le⟩ := record_iff.mp typed
    exact record_iff.mpr ⟨u, v, ix h.1 hx, iy h.2 hy, tail, le⟩
  case variant l x ix =>
    obtain ⟨u, hx, le⟩ := variant_iff.mp typed
    exact variant_iff.mpr ⟨u, ix h hx, le⟩

def independent (v : Expr Op K (Fin d)) (r : Directed.Row d K) :=
  v.isValue && (r.isEmpty || pureIntro v)

theorem independent_iff (ok : independent x c.2 = true) :
    Typing M V s Γ (.letE x e) c ↔
    Typing M V s Γ x (Comp.pure M .top) ∧ Typing M V s (.poly x Γ :: Γ) e c := by
  simp [independent] at ok
  constructor
  · intro typed
    cases typed with
    | letValue _ tx te => exact ⟨widen tx ⟨.top _, row_refl _⟩, te⟩
    | @letComputed _ _ b _ _ _ tx te le =>
      have pure : Typing M V s Γ x (Comp.pure M b.1) := by
        rcases ok.2 with empty | introPure
        · have eq : c.2 = [] := List.isEmpty_iff.mp empty
          exact widen tx ⟨.refl _, fun o ho => by
            change o ∈ ([] : Directed.Row d K)
            rw [← eq]
            exact le.2 o (row_join_left _ _ o ho)⟩
        · exact pureIntro_sound introPure tx
      have body := widen te (c := c) ⟨le.1, fun o ho => le.2 o (row_join_right _ _ o ho)⟩
      refine ⟨widen pure ⟨.top _, row_refl _⟩, ?_⟩
      rw [← infer_exact, lookup_push, sat_push] at body ⊢
      obtain ⟨t, ht, env, uses⟩ := body
      refine ⟨t, ht, env, fun p hp => ?_⟩
      have use := (BindingTyping.mono_iff ..).mp (uses p hp)
      exact .poly (widen pure ⟨use.1, row_refl _⟩) use.2
  · exact fun h => .letValue ok.1 h.1 h.2

namespace Plan

def atBinding (mode : Policy) (x : Expr Op K (Fin d)) (r : Directed.Row d K)
    (rhs : C → Plan C) (body : Plan C) : Plan C :=
  if independent x r then
    scatter (fun ds => every rhs
      ((mode.select ds).map (fun t => (t, [])))) true body.group
  else atLet mode x.isValue r rhs body

theorem atBinding_iff (mode : Policy) {rhs : C → Plan C} {body : Plan C}
    (hx : ∀ a, Holds (BindingLookup M V s Γ) (rhs a) ↔ Typing M V s Γ x a)
    (he : ∀ b, Holds (BindingLookup M V s (b :: Γ)) body ↔ Typing M V s (b :: Γ) e c) :
    Holds (BindingLookup M V s Γ) (atBinding mode x c.2 rhs body) ↔
      Typing M V s Γ (.letE x e) c := by
  unfold atBinding
  split
  · rename_i ok
    rw [independent_iff ok, ← he, lookup_push]
    let R := BindingTyping M V s (.poly x Γ)
    let I := Typing M V s Γ x (Comp.pure M .top)
    have use (p : C) : R p ↔ Typing M V s Γ x (Comp.pure M p.1) :=
      (BindingTyping.poly_iff ..).trans (and_iff_left (row_bottom _))
    have used (p : C) (h : R p) : I := widen ((use p).mp h) ⟨.top _, row_refl _⟩
    rw [scatter_iff _ R I _ _ used, group_iff, eq_self, true_implies]
    intro ds
    rw [every_iff]
    erw [List.forall_mem_map]
    simp only [hx, use]
    exact mode.all ds (fun t => Typing M V s Γ x (Comp.pure M t))
      (fun h le => widen h ⟨le, row_refl _⟩)
  · exact atLet_iff mode hx he

end Plan
end Yulang.Demand
