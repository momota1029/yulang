import Yulang.I146RecordWidthGenericClosureC702

/-! Declaration-side repeated use/escape of a pure lambda, independent
of the visitor. Each escaping value has its own formal instantiation;
all leaves retain the same captured result operator. This is a
structural model for arbitrary pair trees, not a finite shape test. -/
namespace Yulang.I146.C702.Records.UseModel

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding BindingTyping Expr SemanticSignature)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty rowJoin rowLe_refl)

inductive Tree where
  | value
  | call (b : Base)
  | pair (l r : Tree)

def Tree.ast : Tree → Expr s
  | .value => .var 0
  | .call b => .app (.var 0) (.lit b)
  | .pair l r => .pair l.ast r.ast

inductive Args : Tree → Type
  | value (a : Computation) : Args .value
  | call (b : Base) : Args (.call b)
  | pair : Args l → Args r → Args (.pair l r)

def model (F : Computation → Computation) : Args t → Computation
  | .value a => fnValue a (F a) rowEmpty
  | .call b => F (pure (.base b))
  | .pair l r => productComp (model F l) (model F r)

def MonoBody (F : Computation → Computation) : Prop :=
  ∀ a b, Comp.le Common.model a b → Comp.le Common.model (F a) (F b)

def ReadVar (F : Computation → Computation)
    (out : Computation) : Prop :=
  ∃ a, Comp.le Common.model (fnValue a (F a) rowEmpty) out

theorem any_actual_use_tree_has_a_model (S : List SemanticSignature) (Γ : List (Binding s))
    (F : Computation → Computation) (moves : MonoBody F)
    (sound : ∀ out, Typing S Γ (.var 0) out → ReadVar F out)
    (t : Tree) (out : Computation) (typed : Typing S Γ t.ast out) :
    ∃ witness : Args t, Comp.le Common.model (model F witness) out := by
  induction t generalizing out with
  | value =>
    obtain ⟨a,h⟩ := sound _ typed
    exact ⟨.value a,h⟩
  | call b =>
    obtain ⟨a,r,er,fn,arg,h⟩ := (Typing.app_iff _ _ _ _ _).mp typed
    obtain ⟨t,byFn⟩ := sound _ fn
    have fit := (arrow_le t (F t) a r rowEmpty er).mp byFn
    have under := moves (pure (.base b)) t (le_trans _ _ _
      ((Typing.lit_iff _ _ _ _).mp arg) fit.1)
    refine ⟨.call b,le_trans _ (r.1,rowJoin er r.2) _
      ⟨(le_trans _ _ _ under fit.2.1).1,?_⟩ h⟩
    intro k m
    exact .inr ((le_trans _ _ _ under fit.2.1).2 k m)
  | pair l r L R =>
    obtain ⟨a,b,A,B,p ⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
    obtain ⟨lm,x⟩ := L a A
    obtain ⟨rm,y⟩ := R b B
    exact ⟨.pair lm rm,le_trans _ (productComp a b) _
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨x.1,y.1⟩,
        Yulang.I145.C697.ActionScope.join_down x.2 y.2⟩ p⟩

theorem all_models_are_typed_when_every_instantation_is_available
    (S : List SemanticSignature) (Γ : List (Binding s)) (F : Computation → Computation)
    (yes : ∀ out, ReadVar F out → Typing S Γ (.var 0) out) (t : Tree) (w : Args t)
    (out : Computation) (under : Comp.le Common.model (model F w) out) : Typing S Γ t.ast out := by
  induction w generalizing out with
  | value a => exact yes _ ⟨a,under⟩
  | call b =>
    refine .app (a := pure (.base b)) (b := F (pure (.base b))) (ef := rowEmpty)
      (yes _ ⟨_,comp_refl _⟩) (.lit (comp_refl _)) ?_
    exact ⟨under.1,fun k h => h.elim False.elim (under.2 k)⟩
  | pair l r L R => exact .pair (L _ (comp_refl _)) (R _ (comp_refl _)) under

def LambdaModels (S : List SemanticSignature) (Γ : List (Binding s))
    (e : Expr s) (F : Computation → Computation) :=
  ∀ out, Typing S Γ (.lam e) out ↔ ReadVar F out

theorem let_bound_poly_slot_has_exact_instantiations
    (S : List SemanticSignature) (Γ : List (Binding s)) (F : Computation → Computation)
    (e : Expr s) (models : LambdaModels S Γ e F) (out : Computation) :
    Typing S (.poly (.lam e) Γ :: Γ) (.var 0) out ↔ ReadVar F out := by
  constructor
  · intro v
    obtain ⟨read,found,proof⟩ := (Typing.var_iff _ _ _ _).mp v
    have same : read = .poly (.lam e) Γ := (Option.some.inj found).symm
    rw [same] at proof
    have raw := ((BindingTyping.poly_iff _ _ _ _).mp proof).1
    obtain ⟨a,h⟩ := (models _).mp raw
    exact ⟨a,⟨h.1,Common.rowEmpty_le _⟩⟩
  · rintro ⟨a,h⟩
    exact .var rfl (.poly ((models _).mpr ⟨a,⟨h.1,rowLe_refl _⟩⟩) (Common.rowEmpty_le _))

theorem any_ordinary_let_use_tree_has_the_exact_independent_models
    (S : List SemanticSignature) (Γ : List (Binding s)) (F : Computation → Computation) (moves : MonoBody F)
    (e : Expr s) (lambda : LambdaModels S Γ e F) (t : Tree) (out : Computation) :
    Typing S Γ (.letE (.lam e) t.ast) out ↔
      ∃ w : Args t, Comp.le Common.model (model F w) out := by
  rw [Typing.letValue_iff _ _ _ _ _ rfl]
  constructor
  · rintro (⟨_,used⟩ | ⟨old,result,init,used,upper⟩)
    · exact any_actual_use_tree_has_a_model S _ F moves
        (fun z => (let_bound_poly_slot_has_exact_instantiations S Γ F e lambda z).mp) t out used
    · obtain ⟨a,before⟩ := (lambda _).mp init
      have M (z : Computation) (h : Typing S (.mono (pure old.1) :: Γ) (.var 0) z) :
          ReadVar F z := by
        have widened := (mono_var (v := pure old.1) (i := 0) rfl).mp h
        exact ⟨a,le_trans _ (pure old.1) _ ⟨before.1,rowLe_refl _⟩ widened⟩
      obtain ⟨w,model⟩ := any_actual_use_tree_has_a_model S _ F moves M t result used
      exact ⟨w,le_trans _ result _ model ⟨upper.1,fun k h => upper.2 k (.inr h)⟩⟩
  · rintro ⟨w,below⟩
    let a : Computation := (.bottom,rowEmpty)
    have initializer : Typing S Γ (.lam e) (fnValue a (F a) rowEmpty) :=
      (lambda _).mpr ⟨a,comp_refl _⟩
    exact .inl ⟨⟨_,initializer⟩,
      all_models_are_typed_when_every_instantation_is_available S _ F
        (fun z => (let_bound_poly_slot_has_exact_instantiations S Γ F e lambda z).mpr) t w out below⟩

end Yulang.I146.C702.Records.UseModel
