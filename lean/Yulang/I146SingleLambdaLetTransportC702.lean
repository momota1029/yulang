import Yulang.I146GuardChainModelC702

/-! One actual use of a let-bound lambda can be compared to passing the
same lambda directly. This is independent of any Boolean or solver
representation and includes both declarative let alternatives. -/
namespace Yulang.I146.C702.Guard

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding BindingTyping Expr SemanticSignature)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty rowLe_refl)

theorem actual_lambda_can_use_its_pure_value (S : List SemanticSignature) (Γ : List (Binding s))
    (body : Expr s) (value : Computation) (typed : Typing S Γ (.lam body) value) :
    Typing S Γ (.lam body) (pure value.1) := by
  obtain ⟨a,b,inside,upper⟩ := (Typing.lam_iff _ _ _ _).mp typed
  exact .lam (a := a) inside ⟨upper.1,rowLe_refl _⟩

theorem pure_typed_lambda_widens (S : List SemanticSignature) (Γ : List (Binding s)) (body : Expr s)
    (a b : Computation) (typed : Typing S Γ (.lam body) a) (h : Comp.le Common.model a b) :
    Typing S Γ (.lam body) b := by
  obtain ⟨d,r,inside,up⟩ := (Typing.lam_iff _ _ _ _).mp typed
  exact .lam (a := d) inside (le_trans _ _ _ up h)

theorem single_saved_lambda_application_iff_direct (S : List SemanticSignature)
    (Γ : List (Binding s)) (x out : Computation) (body : Expr s) :
    Typing S (.mono x :: Γ) (.letE (.lam body) (.app (.var 1) (.var 0))) out ↔
      Typing S (.mono x :: Γ) (.app (.var 0) (.lam body)) out := by
  rw [Typing.letValue_iff _ _ _ _ _ rfl]
  constructor
  · rintro (⟨_,typed⟩ | ⟨bound,z,initializer,used,upper⟩)
    · obtain ⟨arg,res,row,root,fromSaved,goal⟩ := (Typing.app_iff _ _ _ _ _).mp typed
      have xbelow := (mono_var (v := x) (i := 1) rfl).mp root
      obtain ⟨binding,check,value⟩ := (Typing.var_iff _ _ _ _).mp fromSaved
      have B : binding = .poly (.lam body) (.mono x :: Γ) := (Option.some.inj check).symm
      rw [B] at value
      have P := (BindingTyping.poly_iff _ _ _ _).mp value
      exact .app (.var rfl (.mono xbelow))
        (pure_typed_lambda_widens S _ body (pure arg.1) arg P.1
          ⟨Common.subtype_refl _,P.2⟩) goal
    · obtain ⟨arg,res,row,root,fromSaved,goal⟩ := (Typing.app_iff _ _ _ _ _).mp used
      have xbelow := (mono_var (v := x) (i := 1) rfl).mp root
      have stored := (mono_var (v := pure bound.1) (i := 0) rfl).mp fromSaved
      have directly := pure_typed_lambda_widens S _ body (pure bound.1) arg
        (actual_lambda_can_use_its_pure_value S _ body bound initializer) stored
      refine .app (.var rfl (.mono xbelow)) directly (le_trans _ z _ goal ?_)
      exact ⟨upper.1,fun k seen => upper.2 k (.inr seen)⟩
  · intro cause
    obtain ⟨arg,res,row,root,argument,upper⟩ := (Typing.app_iff _ _ _ _ _).mp cause
    have R := (mono_var (v := x) (i := 0) rfl).mp root
    have stored := actual_lambda_can_use_its_pure_value S _ body arg argument
    exact .inl ⟨⟨_,stored⟩,.app (.var rfl (.mono R))
      (.var rfl (.poly stored (Common.rowEmpty_le _))) upper⟩

end Yulang.I146.C702.Guard
