import Yulang.I146GroundEffectRulesC699

/-! Reuse independent constructor minima for the ordinary structural
portion of the ground readback; widening is treated in both directions. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Arrow (readApp fnValue fixed_function evalRows)
open Yulang.I145.C697.ActionScope (join_down)
open Common (rowJoin)

theorem min_mutual {S : List SemanticSignature} {Γ : List (Binding s)}
    {t : Expr s} {a b : Computation} (h : Minimum S Γ t a)
    (forward : Comp.le Common.model a b) (back : Comp.le Common.model b a) : Minimum S Γ t b := by
  intro out
  exact (h out).trans ⟨fun above => le_trans _ _ _ back above,fun above => le_trans _ _ _ forward above⟩

theorem record_code_min {S : List SemanticSignature} {Γ : List (Binding s)} {e f : Expr s} {a b : Computation}
    (tag : Nat) (left : Minimum S Γ e a) (right : Minimum S Γ f b)
    (safe : Common.Subtype b.1 .emptyRecord) :
    Minimum S Γ (.record tag e f) (Common.record tag a.1 b.1,rowJoin a.2 b.2) := by
  intro out
  rw [Typing.record_iff]
  constructor
  · rintro ⟨x,y,l,r,_,done⟩
    have l0 := (left _).mp l
    have r0 := (right _).mp r
    exact le_trans _ (Common.record tag x.1 y.1,rowJoin x.2 y.2) _
      ⟨Common.common_record_mono tag l0.1 r0.1,join_down l0.2 r0.2⟩ done
  · intro accepted
    exact ⟨a,b,(left _).mpr (comp_refl _),(right _).mpr (comp_refl _),safe,accepted⟩

theorem variant_code_min {S : List SemanticSignature} {Γ : List (Binding s)} {e : Expr s} {a : Computation}
    (tag : Nat) (h : Minimum S Γ e a) :
    Minimum S Γ (.variant tag e) (Common.variant tag a.1,a.2) := by
  intro out
  rw [Typing.variant_iff]
  constructor
  · rintro ⟨r,typing,above⟩
    have floor := (h _).mp typing
    exact le_trans _ (Common.variant tag r.1,r.2) _
      ⟨(Common.common_variant_iff _ _ _).mpr floor.1,floor.2⟩ above
  · intro yes
    exact ⟨a,(h _).mpr (comp_refl _),yes⟩

theorem field_code_min {S : List SemanticSignature} {Γ : List (Binding s)} {e : Expr s} {a : Computation}
    (tag : Nat) (field : Common.Ty) (min : Minimum S Γ e a)
    (read : ∀ t, Common.Subtype a.1 (Common.required tag t) ↔ Common.Subtype field t) :
    Minimum S Γ (.field tag e) (field,a.2) := by
  intro out
  rw [Typing.field_iff]
  constructor
  · rintro ⟨v,r,inside,upper⟩
    have check := (min _).mp inside
    exact le_trans _ (v,r) _ ⟨(read v).mp check.1,check.2⟩ upper
  · intro ok
    exact ⟨field,a.2,(min _).mpr ⟨(read field).mpr (Common.subtype_refl _),Common.rowLe_refl _⟩,ok⟩

theorem applied_known_exact {S : List SemanticSignature} {Γ : List (Binding s)} {f x : Expr s}
    {d r : Computation} {e : Common.Row}
    (fn : Minimum S Γ f (fnValue d r e)) (arg : Minimum S Γ x d) :
    Minimum S Γ (.app f x) (evalRows e r) := by
  intro out
  rw [Typing.app_iff]
  have sem :
      (∃ a b fx, Typing S Γ f (fnValue a b fx) ∧ Typing S Γ x a ∧
        Comp.le Common.model (evalRows fx b) out) ↔ readApp (fnValue d r e) d out := by
    constructor
    · rintro ⟨a,b,fx,call,argT,upper⟩
      exact ⟨a,b,fx,(fn _).mp call,(arg _).mp argT,upper⟩
    · rintro ⟨a,b,fx,call,argT,upper⟩
      exact ⟨a,b,fx,(fn _).mpr call,(arg _).mpr argT,upper⟩
  exact sem.trans ((fixed_function d r d out e).trans
    ⟨And.right,fun h => ⟨comp_refl _,h⟩⟩)

end Yulang.I146.C699.Local.GroundScope
