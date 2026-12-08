import Yulang.I144FamilyModelControlsC692

/-! Source-structural branch elimination for the fallback generator.
A lambda RHS is purifiable under every capture, independently of the
number or shape of generated clauses. No solver is run by this pass. -/
namespace Yulang.I144.C692.Prune
open C691
open C691.ValueLet (underLambda pureable_value_has_only_one_semantic_branch)
open CommonEffectRecursiveSource (Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Declarations Computation)
open CommonEffectFormula (Formula Scheme SchemeEnv)
open CommonEffectRecursiveGeneration (generate decl₂ decl₃ ContextRel)
open CommonEffectRecursiveExact (generate_recursive_single_exact)
open CommonEffectDeclarationInterpretation (renameAll)
open CommonEffectPresence (env₂ fresh₀ fresh₁)
open Core.PresenceGeneration (CompTerm TyTerm RowTerm Comp extend extend_none extend_some exists_comp_ty)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure)

def code : (e : Resolved s) → {α : Type} → Declarations α → SchemeEnv s α →
    CompTerm α → Formula s α
  | .lam b, _, decls, env, out =>
    underLambda (code b (decl₂ decls) (Scheme.mono fresh₀ :: env₂ env) fresh₁) out
  | .letE (.lam v) b, _, decls, env, out =>
    let rhs := code (.lam v) (renameAll some decls) env.lift (CompTerm.pure (.var none))
    .and (.existsSlot rhs) (code b decls (.and rhs (.rowLe .empty (.var none)) :: env) out)
  | e, _, decls, env, out => generate decls env e.embed out
termination_by structural e => e

theorem code_exact :
    (e : Resolved s) → {α : Type} → (S : List SemanticSignature) →
    (decls : Declarations α) → (env : SchemeEnv s α) → (Γ : List (Binding s)) →
    (ρ : α → Computation) → (out : CompTerm α) → (related : ContextRel S decls ρ env Γ) →
    ((code e decls env out).Holds ρ ↔ Typing S Γ e.embed (out.eval Common.model ρ))
  | .lam body, α, S, decls, env, Γ, ρ, out, rel => by
    have h (a z : Computation) :
        ContextRel S (decl₂ decls) (extend (extend ρ a) z)
          (Scheme.mono fresh₀ :: env₂ env) (.mono a :: Γ) := by
      simpa only [decl₂,decl₃,fresh₀,fresh₁,env₂,CompTerm.eval_var,extend_some,extend_none]
        using ((rel.lift a).lift z).mono (fresh₀ : CompTerm (Option (Option α)))
    have eq := generate_recursive_single_exact S (.lam body.embed) env Γ ρ out rel
    refine Iff.trans ?_ eq
    simp only [code,underLambda,generate,Formula.Holds]
    apply exists_congr; intro a
    apply exists_congr; intro b
    apply and_congr _ Iff.rfl
    have orig := generate_recursive_single_exact S body.embed _ _ _ fresh₁ (h a b)
    exact (code_exact body S _ _ _ _ fresh₁ (h a b)).trans orig.symm
  | .letE (.lam v) body, _, S, decls, env, Γ, ρ, out, rel => by
    let rhs := code (.lam v) (renameAll some decls) env.lift (CompTerm.pure (.var none))
    let scheme : Scheme s _ := .and rhs (.rowLe .empty (.var none))
    have arg (c : Computation) :
        rhs.Holds (extend ρ c) ↔ Typing S Γ (.lam v.embed) (pure c.1) := by
      simpa only [rhs,Resolved.embed,CompTerm.eval_pure,TyTerm.eval,extend_none,Yulang.I143.C679.LetEta.pure]
        using code_exact (.lam v) S _ _ _ _ (CompTerm.pure (.var none)) (rel.lift c)
    have hs (c : Computation) :
        scheme.Holds (extend ρ c) ↔ BindingTyping S (.poly (.lam v.embed) Γ) c := by
      simp only [scheme,Formula.Holds,CommonEffectRequestGeneration.RowExpr.eval,arg,extend_none,BindingTyping.poly_iff]
      rfl
    have hb := code_exact body S decls (scheme :: env) (.poly (.lam v.embed) Γ :: Γ) ρ out (rel.cons hs)
    change ((∃ c, rhs.Holds (extend ρ c)) ∧ (code body decls (scheme :: env) out).Holds ρ) ↔ _
    simp only [arg,hb]
    have existsPure := exists_comp_ty Common.model (fun a => Typing S Γ (.lam v.embed) (pure a))
    exact (and_congr existsPure Iff.rfl).trans
      (pureable_value_has_only_one_semantic_branch S Γ (.lam v.embed) body.embed rfl
        (C690.LetComposition.lambda_purifies S Γ _) _).symm
  | .letE (.var i) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.lit l) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.emptyRecord) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.app a b) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.pair a b) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.branch a b c) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.fst a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.snd a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.record l a b) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.field l a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.variant l a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.boundary g a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.request l a) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.handler p l a b c) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .letE (.letE a b) use, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .var i, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .lit l, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .emptyRecord, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .app a b, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .pair a b, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .branch a b c, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .fst a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .snd a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .record l a b, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .field l a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .variant l a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .boundary g a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .request l a, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
  | .handler p l a b c, _, S, _dec, env, Γ, ρ, out, rel => generate_recursive_single_exact S _ env Γ ρ out rel
termination_by structural e => e

end Yulang.I144.C692.Prune
