import Yulang.I146CapturedIdentityVisitC703

/-! Independent source models for a record built under a captured
polymorphic identity and ordinary repeated let uses of that record
closure. The mathematical model is defined on ordinary fields and
rows, not on the produced scheme. -/
namespace Yulang.I146.C703.Capture

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding SemanticSignature Expr)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I146.C702.Records (cheap_named_check_is_valid same_resolved_declared_signatures)
open Yulang.I146.C702.Records.Policy.Trees (ast source_tree_identically_interprets_the_ordinary_use_tree)
open Yulang.I146.C702.Records.UseModel (Tree Args LambdaModels MonoBody model)
open Yulang.I146.C701.FamilyData (named_eval_is_model)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty rowJoin rowLe_refl)

variable {n : Nat} {table : Table n}

def Field.model (v : Fin n → Common.Ty) (a : Computation) : Field table → Computation
  | .formal => a
  | .data e => e.model v
  | .via _ arg => arg.model v a
  | .pair l r => productComp (l.model v a) (r.model v a)
  | .variant k l => (Common.variant k (l.model v a).1,(l.model v a).2)

def model (v : Fin n → Common.Ty) (a : Computation) : Spine table → Computation
  | [] => (Common.model.exactEmpty,rowEmpty)
  | (tag,f)::fs =>
    (Common.record tag (f.model v a).1 (model v a fs).1,rowJoin (f.model v a).2 (model v a fs).2)

theorem fields_evaluate_at_the_real_formal
    (f : Field table) (v : Fin n → Common.Ty) (q : Nat → Computation) (formal : Code n) :
    (f.step formal).code.eval Common.model (decode v q) =
      f.model v (formal.eval Common.model (decode v q)) := by
  induction f with
  | formal => rfl
  | data e => exact named_eval_is_model e v q
  | via _ _ A => exact A
  | pair l r L R =>
    have combine (a b : Step n) :
        ((a.combine .pair b).code.eval Common.model (decode v q)) =
          productComp (a.code.eval Common.model (decode v q)) (b.code.eval Common.model (decode v q)) :=
      Prod.ext rfl (eval_join _ _ _)
    rw [Field.step,combine,L,R]
    rfl
  | variant k l L =>
    change (Common.variant k ((l.step formal).code.eval Common.model (decode v q)).1,
      ((l.step formal).code.eval Common.model (decode v q)).2) = _
    rw [L]
    rfl

theorem record_evaluates_at_the_real_formal
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation) (formal : Code n) :
    (step formal fs).code.eval Common.model (decode v q) =
      model v (formal.eval Common.model (decode v q)) fs := by
  induction fs with
  | nil => rfl
  | cons h t ih =>
    have combine (a b : Step n) :
        ((a.combine (.record h.1) b).code.eval Common.model (decode v q)) =
          (Common.record h.1 (a.code.eval Common.model (decode v q)).1 (b.code.eval Common.model (decode v q)).1,
            rowJoin (a.code.eval Common.model (decode v q)).2 (b.code.eval Common.model (decode v q)).2) :=
      Prod.ext rfl (eval_join _ _ _)
    change ((h.2.step formal).combine (.record h.1) (step formal t)).code.eval Common.model (decode v q) = _
    rw [combine,fields_evaluate_at_the_real_formal,ih]
    rfl

theorem field_model_is_monotone (f : Field table) (v : Fin n → Common.Ty) (a b : Computation)
    (mono : Comp.le Common.model a b) : Comp.le Common.model (f.model v a) (f.model v b) := by
  induction f with
  | formal => exact mono
  | data d => exact comp_refl _
  | via _ _ A => exact A
  | pair l r L R =>
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨L.1,R.1⟩,join_down L.2 R.2⟩
  | variant k f F => exact ⟨(Common.common_variant_iff _ _ _).mpr F.1,F.2⟩

theorem record_model_is_monotone (fs : Spine table) (v : Fin n → Common.Ty) :
    MonoBody (fun a => model v a fs) := by
  intro a b under
  induction fs with
  | nil => exact comp_refl _
  | cons h t I =>
    have G := field_model_is_monotone h.2 v a b under
    exact ⟨Common.common_record_mono h.1 G.1 I.1,join_down G.2 I.2⟩

def Lambda (fs : Spine table) : Resolved 1 := .lam (source fs)

theorem captured_record_lambda_has_independent_models
    (fs : Spine table) (v : Fin n → Common.Ty) (Γ : List (Binding 1))
    (captures : ∀ a j, j ∈ readNames fs → Identity.Exact (semantics (fromFamily table) v) (.mono a::Γ) j) :
    LambdaModels (semantics (fromFamily table) v) Γ (source fs).embed (fun a => model v a fs) := by
  intro out
  rw [Typing.lam_iff]
  have body (a out : Computation) :
      Typing (semantics (fromFamily table) v) (.mono a::Γ) (source fs).embed out ↔
        Comp.le Common.model (model v a fs) out := by
    let formal : Code n := .var (localName 0)
    let q : Nat → Computation := fun _ => a
    have compared := spine_is_exact_in_its_lexical_semantics fs v q (.mono a::Γ) formal rfl
      (captures a) out
    have all := fun w seen => cheap_named_check_is_valid (decode v q) (every_record_width_constraint_is_safe fs formal w seen)
    refine compared.trans ?_
    change (AllNeeds (decode v q) (step formal fs).needs ∧
      Comp.le Common.model ((step formal fs).code.eval Common.model (decode v q)) out) ↔ _
    rw [record_evaluates_at_the_real_formal fs v q formal]
    exact ⟨And.right,fun h => ⟨all,h⟩⟩
  constructor
  · rintro ⟨a,b,typed,upper⟩
    exact ⟨a,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,(body a b).mp typed,rowLe_refl _⟩) upper⟩
  · rintro ⟨a,upper⟩
    exact ⟨a,model v a fs,(body a _).mpr (comp_refl _),upper⟩

def OneCaptured (fs : Spine table) : Prop := ∀ j ∈ readNames fs, j = 1

theorem captured_identity_source_context_suffices_for_its_record_lambda
    (fs : Spine table) (v : Fin n → Common.Ty) (Γ : List (Binding 1))
    (known : OneCaptured fs) :
    LambdaModels (semantics (fromFamily table) v) (.poly (.lam Identity.body) Γ::Γ)
      (source fs).embed (fun a => model v a fs) := by
  apply captured_record_lambda_has_independent_models
  intro a j m
  obtain rfl := known j m
  exact Identity.read_poly_identity_is_exact_under_any_local_prefix _ _ Γ _ rfl

def program (fs : Spine table) (t : Tree) : Resolved 1 :=
  .letE idAst (.letE (Lambda fs) (ast t))

theorem outer_identity_let_uses_the_exact_polymorphic_context
    (S : List SemanticSignature) (Γ : List (Binding s)) (e : Expr s) (out : Computation) :
    Typing S Γ (.letE (.lam Identity.body) e) out ↔
      Typing S (.poly (.lam Identity.body) Γ::Γ) e out := by
  have pu : Yulang.I144.C690.LetComposition.CanPurify S Γ (.lam Identity.body) :=
    fun a typed => Yulang.I146.C702.Guard.actual_lambda_can_use_its_pure_value S Γ _ a typed
  rw [Yulang.I144.C691.ValueLet.pureable_value_has_only_one_semantic_branch _ _ _ _ rfl pu]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  let a : Computation := (.bottom,rowEmpty)
  exact ⟨(Identity.one a).1,.lam (.var rfl (.mono (comp_refl a))) (comp_refl _)⟩

theorem ordinary_nested_capture_and_any_use_tree_has_its_entire_model_set
    (fs : Spine table) (t : Tree) (known : OneCaptured fs)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,program fs t⟩) v out ↔
      ∃ w : Args t, Comp.le Common.model (Yulang.I146.C702.Records.UseModel.model (fun a => model v a fs) w) out := by
  change Typing (Yulang.I143.C689.SymbolicTyping.semantics table v) []
    (.letE (.lam Identity.body) (.letE (.lam (source fs).embed) (ast t).embed)) out ↔ _
  rw [outer_identity_let_uses_the_exact_polymorphic_context,source_tree_identically_interprets_the_ordinary_use_tree]
  rw [← same_resolved_declared_signatures]
  exact Yulang.I146.C702.Records.UseModel.any_ordinary_let_use_tree_has_the_exact_independent_models _ _ _
    (record_model_is_monotone fs v) _ (captured_identity_source_context_suffices_for_its_record_lambda fs v [] known)
    t out

end Yulang.I146.C703.Capture
