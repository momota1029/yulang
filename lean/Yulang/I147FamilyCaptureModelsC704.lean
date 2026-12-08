import Yulang.I146ActualFusedResumeControlsC703
import Yulang.I146CapturedRecordUseSemanticsC703

/-! Independent ordinary typing of a lexical value-let prefix followed
by a finite tree of saved-value uses and one closed aligned send at
the actual outer binder. This abstracts both published family
controls over tree shape, base literals, record labels, operation
sites and the full centre table. -/
namespace Yulang.I147.C704.FamilyBoundary

open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Inference (Base)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (comp_refl pure)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I146.C701.Send (Sites independent_send_minimum)
open Yulang.I146.C702.Records.UseModel (Tree Args model MonoBody LambdaModels ReadVar)
open Yulang.I146.C702.Records.Policy.Trees (ast source_tree_identically_interprets_the_ordinary_use_tree)
open Yulang.I146.C703
open Common (rowEmpty rowJoin rowLe_refl)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

inductive Mode where
  | id
  | record (tag : Nat)

def Mode.rootIndex : Mode → Nat
  | .id => 1
  | .record _ => 2

def Mode.fields (tag : Nat) : Capture.Spine table := [(tag,.via 1 .formal)]

def Mode.body (m : Mode) (v : Fin n → Common.Ty) (arg : Computation) : Computation :=
  match m with
  | .id => arg
  | .record k => Capture.model (table := table) v arg (Mode.fields k)

theorem Mode.body_mono (m : Mode) (v : Fin n → Common.Ty) :
    MonoBody (m.body (table := table) v) := by
  cases m with
  | id => exact fun _ _ h => h
  | record tag => exact Capture.record_model_is_monotone (Mode.fields tag) v

def Mode.core (m : Mode) (t : Tree) (p : Sites table) : Resolved 1 :=
  .pair (ast t) (.app p.input.ast (.var m.rootIndex))

def Mode.within (m : Mode) (t : Tree) (p : Sites table) : Resolved 1 :=
  match m with
  | .id => .letE Capture.idAst (m.core t p)
  | .record k => .letE Capture.idAst (.letE (Capture.Lambda (Mode.fields (table := table) k)) (m.core t p))

def Mode.input (m : Mode) (t : Tree) (p : Sites table) : SymbolicEntry.Input n :=
  ⟨table,.lam (m.within t p)⟩

def bound (p : Sites table) (v : Fin n → Common.Ty) : Computation :=
  pure (v p.ref.center)

def sent (p : Sites table) (v : Fin n → Common.Ty) : Computation :=
  FixedSend.requested p.ref.declaration (v p.ref.center)

theorem aligned_send_at_an_actual_outer_slot
    (p : Sites table) (v : Fin n → Common.Ty) (Γ : List (Binding 1))
    (j : Nat) (formal out : Computation) (look : Γ[j]? = some (.mono formal)) :
    Typing (SymbolicTyping.semantics table v) Γ (.app p.input.ast.embed (.var j)) out ↔
      Comp.le Common.model formal (bound p v) ∧ Comp.le Common.model (sent p v) out := by
  let S := SymbolicTyping.semantics table v
  have closed : Yulang.I144.C691.ScopeSupport.bounded 0 p.input.ast = true := rfl
  have expr (c : Computation) :
      Typing S Γ p.input.ast.embed c ↔ Comp.le Common.model (FixedSend.minimum p.ref.declaration (v p.ref.center)) c :=
    (Yulang.I144.C691.ScopeSupport.closed_env S p.input.ast closed Γ c).trans (independent_send_minimum (s := 1) p v c)
  constructor
  · intro known
    obtain ⟨a,b,er,fn,arg,upper⟩ := (Typing.app_iff _ _ _ _ _).mp known
    have fits := (expr _).mp fn
    have arr := (arrow_le (bound p v) (sent p v) a b rowEmpty er).mp fits
    refine ⟨le_trans _ _ _ ((mono_var look).mp arg) arr.1,le_trans _ _ _ arr.2.1 ?_⟩
    exact ⟨upper.1,fun k got => upper.2 k (.inr got)⟩
  · rintro ⟨arg,out⟩
    refine .app (a := bound p v) (b := sent p v) (ef := rowEmpty)
      ((expr _).mpr (comp_refl _)) ((mono_var look).mpr arg) ?_
    exact ⟨out.1,fun k h => h.elim False.elim (out.2 k)⟩

theorem any_pure_lambda_let_may_use_its_ordinary_poly_context
    (S : List SemanticSignature) (Γ : List (Binding 1)) (body use : Expr 1)
    (F : Computation → Computation) (fits : LambdaModels S Γ body F) (out : Computation) :
    Typing S Γ (.letE (.lam body) use) out ↔
      Typing S (.poly (.lam body) Γ :: Γ) use out := by
  have purify : Yulang.I144.C690.LetComposition.CanPurify S Γ (.lam body) :=
    fun v h => Yulang.I146.C702.Guard.actual_lambda_can_use_its_pure_value S Γ _ v h
  rw [Yulang.I144.C691.ValueLet.pureable_value_has_only_one_semantic_branch _ _ _ _ rfl purify]
  constructor
  · exact And.right
  · intro typed
    let a : Computation := (.bottom,rowEmpty)
    exact ⟨⟨(fnValue a (F a) rowEmpty).1,(fits _).mpr ⟨a,comp_refl _⟩⟩,typed⟩

theorem ordinary_components_have_one_exact_product_model
    (m : Mode) (t : Tree) (p : Sites table) (v : Fin n → Common.Ty)
    (Γ : List (Binding 1)) (formal out : Computation)
    (root : Γ[m.rootIndex]? = some (.mono formal))
    (available : ∀ out, Typing (SymbolicTyping.semantics table v) Γ (.var 0) out ↔
      ReadVar (m.body (table := table) v) out) :
    Typing (SymbolicTyping.semantics table v) Γ (m.core t p).embed out ↔
      Comp.le Common.model formal (bound p v) ∧ ∃ w : Args t,
        Comp.le Common.model (productComp (model (m.body (table := table) v) w) (sent p v)) out := by
  let S := SymbolicTyping.semantics table v
  let F := m.body (table := table) v
  change Typing S Γ (.pair (ast t).embed (.app p.input.ast.embed (.var m.rootIndex))) out ↔ _
  rw [source_tree_identically_interprets_the_ordinary_use_tree,Typing.pair_iff]
  constructor
  · rintro ⟨a,b,ha,hb,upper⟩
    obtain ⟨fit,seen⟩ := (aligned_send_at_an_actual_outer_slot p v Γ _ formal b root).mp hb
    obtain ⟨w,wm⟩ := Yulang.I146.C702.Records.UseModel.any_actual_use_tree_has_a_model S Γ F
      (m.body_mono v) (fun v => (available v).mp) t a ha
    exact ⟨fit,w,le_trans _ (productComp a b) _
      (Yulang.I145.C696.Readback.RecordGap.product_le wm seen) upper⟩
  · rintro ⟨fit,w,upper⟩
    exact ⟨_,_,
      Yulang.I146.C702.Records.UseModel.all_models_are_typed_when_every_instantation_is_available
        S Γ F (fun x => (available x).mpr) t w _ (comp_refl _),
      (aligned_send_at_an_actual_outer_slot p v Γ _ formal _ root).mpr ⟨fit,comp_refl _⟩,upper⟩

theorem independent_let_body_models
    (m : Mode) (t : Tree) (p : Sites table) (v : Fin n → Common.Ty) (formal out : Computation) :
    Typing (SymbolicTyping.semantics table v) [.mono formal] (m.within t p).embed out ↔
      Comp.le Common.model formal (bound p v) ∧ ∃ w : Args t,
        Comp.le Common.model (productComp (model (m.body (table := table) v) w) (sent p v)) out := by
  let S := SymbolicTyping.semantics table v
  let Γ : List (Binding 1) := [.mono formal]
  let IdB : Binding 1 := .poly (.lam Identity.body) Γ
  cases m with
  | id =>
    change Typing S Γ (.letE (.lam Identity.body) ((Mode.id.core t p).embed)) out ↔ _
    rw [Capture.outer_identity_let_uses_the_exact_polymorphic_context]
    exact ordinary_components_have_one_exact_product_model .id t p v (IdB::Γ) formal out rfl
      (Identity.read_poly_identity_is_exact_under_any_local_prefix S (IdB::Γ) Γ 0 rfl)
  | record k =>
    let fs : Capture.Spine table := Mode.fields k
    let F := fun a => Capture.model v a fs
    let e := (Capture.source fs).embed
    change Typing S Γ (.letE (.lam Identity.body) (.letE (.lam e) ((Mode.record k).core t p).embed)) out ↔ _
    rw [Capture.outer_identity_let_uses_the_exact_polymorphic_context]
    have known : Capture.OneCaptured fs := by
      intro j mem
      change j ∈ [1] at mem
      exact List.mem_singleton.mp mem
    have cert := Capture.captured_identity_source_context_suffices_for_its_record_lambda fs v Γ known
    rw [Yulang.I146.C702.Records.same_resolved_declared_signatures] at cert
    change LambdaModels S (IdB::Γ) e F at cert
    rw [any_pure_lambda_let_may_use_its_ordinary_poly_context S (IdB::Γ) e _ F cert out]
    exact ordinary_components_have_one_exact_product_model (.record k) t p v (.poly (.lam e) (IdB::Γ)::IdB::Γ)
      formal out rfl (Yulang.I146.C702.Records.UseModel.let_bound_poly_slot_has_exact_instantiations _ _ _ _ cert)

theorem entire_source_lambda_has_an_independent_public_model
    (m : Mode) (t : Tree) (p : Sites table) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) (m.input t p)) v out ↔
      ∃ w : Args t, Comp.le Common.model
        (fnValue (bound p v) (productComp (model (m.body (table := table) v) w) (sent p v)) rowEmpty) out := by
  change Typing (SymbolicTyping.semantics table v) [] (.lam (m.within t p).embed) out ↔ _
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨a,b,h,upper⟩
    obtain ⟨under,w,proof⟩ := (independent_let_body_models m t p v a b).mp h
    exact ⟨w,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨under,proof,rowLe_refl _⟩) upper⟩
  · rintro ⟨w,above⟩
    refine ⟨_,_,(independent_let_body_models m t p v _ _).mpr ?_,above⟩
    exact ⟨comp_refl _,w,comp_refl _⟩

end Yulang.I147.C704.FamilyBoundary
