import Yulang.DemandPorts

/-!
# Eliminating a witness at a conditional least computation

The guard captures all obligations required for the least computation
to be available in this environment. The binder determines whether its
effects are paid immediately, on demand, or through a handler.
-/

namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K

variable {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {x y z : Expr Op K (Fin d)} {p c : Comp (model d K)} {G : Prop}

/-- Independent pure uses can all receive the same least value.
A computed binding also pays the row of its right-hand side. -/
theorem let_min (hx : ∀ a, Typing M V s Γ x a ↔ G ∧ Comp.le M p a) :
    Typing M V s Γ (.letE x y) c ↔ G ∧ RowLe p.2 c.2 ∧
      Typing M V s (.mono (Comp.pure M p.1) :: Γ) y c := by
  constructor
  · intro ok
    cases ok with
    | letComputed decl used le =>
      obtain ⟨guard, low⟩ := (hx _).mp decl
      exact ⟨guard, fun o ho => le.2 o (row_join_left _ _ o (low.2 o ho)),
        narrow_return low (widen used ⟨le.1, fun o ho => le.2 o (row_join_right _ _ o ho)⟩)⟩
    | letValue _ decl used =>
      obtain ⟨guard, low⟩ := (hx _).mp decl
      refine ⟨guard, fun o ho => row_bottom _ o (low.2 o ho), ?_⟩
      rw [← infer_exact, lookup_push, sat_push] at used ⊢
      obtain ⟨trace, path, env, demands⟩ := used
      refine ⟨trace, path, env, fun t ht => ?_⟩
      have instanceTy := ((BindingTyping.poly_iff ..).mp (demands t ht)).1
      exact .mono ⟨((hx _).mp instanceTy).2.1, row_bottom _⟩
  · rintro ⟨guard, row, body⟩
    exact .letComputed ((hx p).mpr ⟨guard, .refl _, row_refl _⟩) body
      ⟨.refl _, row_join_least row (row_refl _)⟩

/-- An immediate lambda application stores the entire computation. -/
theorem beta_min (hx : ∀ a, Typing M V s Γ x a ↔ G ∧ Comp.le M p a) :
    Typing M V s Γ (.app (.lam y) x) c ↔ G ∧ Typing M V s (.mono p :: Γ) y c := by
  constructor
  · intro ok
    obtain ⟨u, hf, hu⟩ := app_iff.mp ok
    obtain ⟨guard, low⟩ := (hx _).mp hu
    obtain ⟨v, w, hw, le⟩ := (Typing.lam_iff ..).mp hf
    obtain ⟨dom, cod⟩ := arrowBounds (p := v) (q := w) (a := u) (b := c) le.1
    have arg : Comp.le M p v := ⟨.trans low.1 dom.1, fun o ho => dom.2 o (low.2 o ho)⟩
    have body := widen hw cod
    refine ⟨guard, ?_⟩
    rw [← infer_exact] at body ⊢
    exact narrow_close arg body
  · rintro ⟨guard, body⟩
    exact app_iff.mpr ⟨p, .lam body ⟨.refl _, row_bottom _⟩,
      (hx p).mpr ⟨guard, .refl _, row_refl _⟩⟩

/-- The same action result determines the return parameter, the resumed
computation, and the residual effect check. -/
theorem handler_min {op : Op} (hx : ∀ a, Typing M V s Γ x a ↔ G ∧ Comp.le M p a) :
    Typing M V s Γ (.handler op x y z) c ↔ G ∧
      Typing M V s (.mono (Comp.pure M p.1) :: Γ) y c ∧
      Typing M V s (.mono (Comp.pure M (s op).input) ::
        .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) p)) :: Γ) z c ∧
      RowLe ((A).residual [(s op).key] p.2) c.2 := by
  rw [handler_iff]
  constructor
  · rintro ⟨_, tx, ty, tz, row⟩
    obtain ⟨guard, low⟩ := (hx _).mp tx
    exact ⟨guard, narrow_return low ty, narrow_operation low tz,
      fun o ho => row o (residual_mono _ low.2 o ho)⟩
  · rintro ⟨guard, ty, tz, row⟩
    exact ⟨p, (hx p).mpr ⟨guard, .refl _, row_refl _⟩, ty, tz, row⟩

end Yulang.Demand.Interface
