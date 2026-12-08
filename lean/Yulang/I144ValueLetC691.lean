import Yulang.I144DirectGroundC691
namespace Yulang.I144.C691.ValueLet
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure)

theorem pureable_value_has_only_one_semantic_branch
    (S : List SemanticSignature) (Γ : List (Binding s)) (v b : Expr s)
    (isvalue : v.isValue = true) (p : C690.LetComposition.CanPurify S Γ v) (out : Computation) :
    Typing S Γ (.letE v b) out ↔
      (∃ a, Typing S Γ v (pure a)) ∧ Typing S (.poly v Γ :: Γ) b out := by
  constructor
  · intro original
    have pureType : ∃ a, Typing S Γ v (pure a) := by
      cases original with
      | letValue test value body => exact ⟨_,value⟩
      | letComputed value body wider => exact ⟨_,p _ value⟩
    exact ⟨pureType,(C690.LetComposition.fixed_capture_value_let S Γ v b isvalue p pureType out).mp original⟩
  · rintro ⟨⟨_,t⟩,b⟩
    exact .letValue isvalue t b

theorem pureable_let_under_lambda (S : List SemanticSignature) (Γ : List (Binding s))
    (v body : Expr s) (isvalue : v.isValue = true)
    (p : ∀ a : Computation, C690.LetComposition.CanPurify S (.mono a :: Γ) v) (out : Computation) :
    Typing S Γ (.lam (.letE v body)) out ↔
      ∃ a b, (∃ ty, Typing S (.mono a :: Γ) v (pure ty)) ∧
        Typing S (.poly v (.mono a :: Γ) :: .mono a :: Γ) body b ∧
        Comp.le Common.model (pure (Comp.arrow Common.model a b)) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨a,b,t,sub⟩
    obtain ⟨known,body⟩ := (pureable_value_has_only_one_semantic_branch S (.mono a :: Γ) v body isvalue (p a) b).mp t
    exact ⟨a,b,known,body,sub⟩
  · rintro ⟨a,b,known,body,sub⟩
    exact ⟨a,b,(pureable_value_has_only_one_semantic_branch S (.mono a :: Γ) v _ isvalue (p a) b).mpr ⟨known,body⟩,sub⟩



open Core.PresenceGeneration (CompTerm TyTerm RowTerm extend extend_none extend_some
  exists_comp_ty)
open CommonEffectRecursiveSource (BindingTyping)
open CommonEffectFormula (Formula)
open CommonEffectRecursiveGeneration (generate ContextRel)
open CommonEffectFormula (Scheme SchemeEnv)
open CommonEffectRecursiveExact (generate_recursive_single_exact)
open CommonEffectRequestGeneration (Declarations)
open CommonEffectDeclarationInterpretation (renameAll)
open CommonEffectPresence (fresh₀ fresh₁ lift₂ env₂)
open CommonEffectRecursiveGeneration (decl₂ decl₃)

def generalised (decls : Declarations α) (env : SchemeEnv s α) (v b : Expr s)
    (out : CompTerm α) : Formula s α :=
  let value := generate (renameAll some decls) env.lift v (CompTerm.pure (.var none))
  .and (.existsSlot value) (generate decls (.and value (.rowLe .empty (.var none)) :: env) b out)

theorem generalised_models (S : List SemanticSignature) (decls : Declarations α)
    (env : SchemeEnv s α) (Γ : List (Binding s)) (v b : Expr s)
    (ρ : α → Computation) (out : CompTerm α) (rel : ContextRel S decls ρ env Γ) :
    (generalised decls env v b out).Holds ρ ↔
      (∃ a, Typing S Γ v (pure a)) ∧ Typing S (.poly v Γ :: Γ) b (out.eval Common.model ρ) := by
  let g := generate (renameAll some decls) env.lift v (CompTerm.pure (.var none))
  let scheme : Yulang.CommonEffectFormula.Scheme s α := .and g (.rowLe .empty (.var none))
  have hv (c : Computation) : g.Holds (extend ρ c) ↔ Typing S Γ v (pure c.1) := by
    simpa only [g, decl₂, decl₃, CompTerm.eval_pure, TyTerm.eval, extend_none, Yulang.I143.C679.LetEta.pure]
      using generate_recursive_single_exact S v _ Γ _ (CompTerm.pure (.var none)) (rel.lift c)
  have hs (c : Computation) : scheme.Holds (extend ρ c) ↔ BindingTyping S (.poly v Γ) c := by
    simp only [scheme, Formula.Holds, CommonEffectRequestGeneration.RowExpr.eval, hv, extend_none,
      BindingTyping.poly_iff]
    rfl
  have hb := generate_recursive_single_exact S b (scheme :: env) _ ρ out (rel.cons hs)
  change ((∃ c, g.Holds (extend ρ c)) ∧ (generate decls (scheme :: env) b out).Holds ρ) ↔ _
  simp only [hv, hb]
  exact and_congr (exists_comp_ty Common.model (fun a => Typing S Γ v (pure a))) Iff.rfl

theorem generalised_exact (S : List SemanticSignature) (decls : Declarations α)
    (env : SchemeEnv s α) (Γ : List (Binding s)) (v b : Expr s)
    (ρ : α → Computation) (out : CompTerm α) (rel : ContextRel S decls ρ env Γ)
    (value : v.isValue = true) (can : C690.LetComposition.CanPurify S Γ v) :
    (generalised decls env v b out).Holds ρ ↔ Typing S Γ (.letE v b) (out.eval Common.model ρ) :=
  (generalised_models S decls env Γ v b ρ out rel).trans
    (pureable_value_has_only_one_semantic_branch S Γ v b value can _).symm

def underLambda (body : Formula s (Option (Option α))) (out : CompTerm α) : Formula s α :=
  .existsSlot (.existsSlot (.and body
     (Formula.compLe (CompTerm.pure (CompTerm.arrow fresh₀ fresh₁)) (lift₂ out))))

theorem generalised_lambda_exact (S : List SemanticSignature) (decls : Declarations α)
    (env : SchemeEnv s α) (Γ : List (Binding s)) (v b : Expr s)
    (ρ : α → Computation) (out : CompTerm α) (rel : ContextRel S decls ρ env Γ)
    (value : v.isValue = true)
    (can : ∀ a : Computation, C690.LetComposition.CanPurify S (.mono a :: Γ) v) :
    (underLambda (generalised (decl₂ decls) (Yulang.CommonEffectFormula.Scheme.mono fresh₀ :: env₂ env) v b fresh₁) out).Holds ρ
      ↔ (generate decls env (.lam (.letE v b)) out).Holds ρ := by
  have localRel (a z : Computation) :
      ContextRel S (decl₂ decls) (extend (extend ρ a) z) (Yulang.CommonEffectFormula.Scheme.mono fresh₀ :: env₂ env) (.mono a :: Γ) := by
    simpa only [decl₂, decl₃, fresh₀, fresh₁, env₂, CompTerm.eval_var, extend_some, extend_none]
      using ((rel.lift a).lift z).mono (fresh₀ : CompTerm (Option (Option α)))
  simp only [underLambda,generate,Formula.Holds]
  apply exists_congr; intro a
  apply exists_congr; intro z
  apply and_congr
  · have g := generalised_exact S (decl₂ decls) _ (.mono a :: Γ) v b
        (extend (extend ρ a) z) fresh₁ (localRel a z) value (can a)
    exact g.trans (generate_recursive_single_exact S (.letE v b) _ _ _ fresh₁ (localRel a z)).symm
  · exact Iff.rfl

end Yulang.I144.C691.ValueLet
