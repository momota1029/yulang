import Yulang.I146PolymorphicRecordUseModelsC702
import Yulang.I146SingleLambdaLetTransportC702

/-! §10.5 and §10.26.5: a captured polymorphic identity is
independent of its enclosing lexical context, but a computed let
stores just one instance. These contracts are declarative only;
no result of the visitor or solver is assumed. -/
namespace Yulang.I146.C703.Identity

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding BindingTyping Expr SemanticSignature)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty rowLe_refl)

def body : Expr s := .var 0

def one (a : Computation) : Computation := fnValue a a rowEmpty

def IdentityValue (u : Computation) : Prop := ∃ a, Comp.le Common.model (one a) u

def Covers (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) : Prop :=
  ∀ out, Typing S Γ (.var j) out → IdentityValue out

def Exact (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) : Prop :=
  ∀ out, Typing S Γ (.var j) out ↔ IdentityValue out

theorem identity_lambda_has_exactly_its_instantiations (S : List SemanticSignature) (Γ : List (Binding s))
    (out : Computation) :
    Typing S Γ (.lam body) out ↔ IdentityValue out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨a,b,h,up⟩
    have typed : Typing S (.mono a::Γ) (.var 0) b := h
    have under := (mono_var (Γ := .mono a::Γ) (v := a) (i := 0) rfl).mp typed
    have good : Comp.le Common.model (one a) (fnValue a b rowEmpty) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,under,rowLe_refl _⟩
    exact ⟨a,le_trans _ _ _ good up⟩
  · rintro ⟨a,up⟩
    exact ⟨a,a,.var rfl (.mono (comp_refl _)),up⟩

theorem read_poly_identity_is_exact_under_any_local_prefix (S : List SemanticSignature)
    (Γ captured : List (Binding s)) (j : Nat) (get : Γ[j]? = some (.poly (.lam body) captured)) :
    Exact S Γ j := by
  intro out
  rw [Typing.var_iff,CommonEffectRecursiveSource.BindingLookup,get]
  constructor
  · rintro ⟨b,eq,typed⟩
    obtain rfl := Option.some.inj eq.symm
    obtain ⟨known,_⟩ := (BindingTyping.poly_iff _ _ _ _).mp typed
    obtain ⟨a,lower⟩ := (identity_lambda_has_exactly_its_instantiations S captured _).mp known
    exact ⟨a,⟨lower.1,Common.rowEmpty_le _⟩⟩
  · rintro ⟨a,upper⟩
    refine ⟨_,rfl,.poly ?_ (Common.rowEmpty_le _)⟩
    exact (identity_lambda_has_exactly_its_instantiations S captured _).mpr
      ⟨a,⟨upper.1,rowLe_refl _⟩⟩

theorem mono_read_retains_soundness_but_not_generalization
    (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) (u : Computation)
    (chosen : IdentityValue u) (get : Γ[j]? = some (.mono (pure u.1))) : Covers S Γ j := by
  intro out sense
  obtain ⟨a,p⟩ := chosen
  have go := (mono_var get).mp sense
  exact ⟨a,le_trans _ (pure u.1) _ ⟨p.1,rowLe_refl _⟩ go⟩

theorem reading_a_captured_identity_does_not_narrow_its_successful_argument
    (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) (argument : Expr s)
    (fits : Covers S Γ j) (out : Computation) (typed : Typing S Γ (.app (.var j) argument) out) :
    ∃ a, Typing S Γ argument a ∧ Comp.le Common.model a out := by
  obtain ⟨d,result,row,fn,arg,upper⟩ := (Typing.app_iff _ _ _ _ _).mp typed
  obtain ⟨a,inside⟩ := fits _ fn
  have first := (arrow_le a a d result rowEmpty row).mp inside
  have second := le_trans _ a _ first.1 first.2.1
  refine ⟨d,arg,le_trans _ (result.1,Common.rowJoin row result.2) _ ⟨second.1,?_⟩ upper⟩
  intro k m
  exact .inr (second.2 k m)

theorem true_polymorphic_identity_call_can_pass_through_each_argument_result
    (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) (argument : Expr s)
    (fits : Exact S Γ j) (a out : Computation) (input : Typing S Γ argument a)
    (upper : Comp.le Common.model a out) :
    Typing S Γ (.app (.var j) argument) out := by
  have fn := (fits (one a)).mpr ⟨a,comp_refl _⟩
  refine .app (a := a) (b := a) (ef := rowEmpty) fn input ⟨upper.1,?_⟩
  intro k s
  exact s.elim False.elim (upper.2 k)

theorem true_polymorphic_identity_preserves_the_entire_result_set_of_its_argument
    (S : List SemanticSignature) (Γ : List (Binding s)) (j : Nat) (argument : Expr s)
    (fits : Exact S Γ j) (out : Computation) :
    Typing S Γ (.app (.var j) argument) out ↔
      ∃ a, Typing S Γ argument a ∧ Comp.le Common.model a out := by
  constructor
  · exact reading_a_captured_identity_does_not_narrow_its_successful_argument _ _ _ _
      (fun c => (fits c).mp) _
  · rintro ⟨a,typed,upper⟩
    exact true_polymorphic_identity_call_can_pass_through_each_argument_result _ _ _ _ fits _ _
      typed upper

def chain : List Nat → Expr s → Expr s
  | [],x => x
  | i::js,x => .app (.var i) (chain js x)

theorem finite_identity_chain_sound_in_a_weakened_lexical_environment
    (S : List SemanticSignature) (Γ : List (Binding s)) (js : List Nat) (x : Expr s)
    (reads : ∀ j ∈ js, Covers S Γ j) (out : Computation)
    (typed : Typing S Γ (chain js x) out) :
    ∃ a, Typing S Γ x a ∧ Comp.le Common.model a out := by
  induction js generalizing out with
  | nil => exact ⟨out,typed,comp_refl _⟩
  | cons j js ih =>
    obtain ⟨inside,now,up⟩ := reading_a_captured_identity_does_not_narrow_its_successful_argument
      S Γ j (chain js x) (reads j List.mem_cons_self) out typed
    obtain ⟨a,h,t⟩ := ih (fun k m => reads k (List.mem_cons_of_mem _ m)) _ now
    exact ⟨a,h,le_trans _ _ _ t up⟩

theorem any_finite_poly_identity_chain_preserves_every_result
    (S : List SemanticSignature) (Γ : List (Binding s)) (js : List Nat) (x : Expr s)
    (reads : ∀ j ∈ js, Exact S Γ j) (out : Computation)
    (typed : Typing S Γ x out) : Typing S Γ (chain js x) out := by
  induction js with
  | nil => exact typed
  | cons j js ih =>
    exact true_polymorphic_identity_call_can_pass_through_each_argument_result
      _ _ _ _ (reads j List.mem_cons_self) out out
      (ih (fun k m => reads k (List.mem_cons_of_mem _ m))) (comp_refl _)

end Yulang.I146.C703.Identity
