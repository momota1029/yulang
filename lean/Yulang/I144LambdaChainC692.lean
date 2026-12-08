import Yulang.I144ClauseCountC692

/-! An unbounded concrete source family: semantically redundant generalisation
alternatives cause an exact 2^k branch product; the pruned generator has one.
The statement concerns allocation size, not a lower bound on all inference. -/
namespace Yulang.I144.C692.LambdaChain
open CommonEffectFormula (Formula Scheme SchemeEnv)
open CommonEffectRecursiveGeneration (generate decl₂ decl₃)
open CommonEffectRequestGeneration (Declarations RowExpr)
open CommonEffectClauseNormalisation (normalise ordinaryUpper)
open CommonEffectDeclarationInterpretation (renameAll)
open CommonEffectPresence (env₂ fresh₀ fresh₁ lift₂)
open Core.PresenceGeneration (CompTerm RowTerm)
open Yulang.I141.C675 (Resolved)
open ClauseCount (branches)
open C691.ValueLet (underLambda)

def source (s : Nat) : Nat → Resolved s
  | 0 => .lit .unit
  | k+1 => .letE (.lam (.var 0)) (source s k)

theorem comp_count (a b : CompTerm α) :
    branches (Formula.compLe (scopes := s) a b) = some 1 := by
  rfl

theorem mono_lookup_count (env : SchemeEnv s α) (a b : CompTerm α) :
    branches (Scheme.lookup (Scheme.mono a :: env) 0 b) = some 1 := by
  rfl

theorem identity_count (decls : Declarations α) (env : SchemeEnv s α) (out : CompTerm α) :
    branches (generate decls env ((.lam (.var 0) : Resolved s).embed) out) = some 1 := by
  simp [Resolved.embed, generate, mono_lookup_count, branches, comp_count]

theorem prune_identity_count (decls : Declarations α) (env : SchemeEnv s α) (out : CompTerm α) :
    branches (Prune.code (.lam (.var 0)) decls env out) = some 1 := by
  simpa only [Prune.code,underLambda,Resolved.embed,generate] using identity_count decls env out

theorem original_count (k : Nat) (decls : Declarations α) (env : SchemeEnv s α) (out : CompTerm α) :
    branches (generate decls env (source s k).embed out) = some (2^k) := by
  induction k generalizing α with
  | zero => simpa [source,Resolved.embed,generate] using comp_count (s := s) (CompTerm.pure (.base .unit)) out
  | succ k ih =>
    simp only [source,Resolved.embed,generate,CommonEffectRecursiveSource.Expr.isValue,ite_true]
    simp [branches, mono_lookup_count, ih, comp_count, Nat.pow_succ, Nat.mul_two]

theorem pruned_count (k : Nat) (decls : Declarations α) (env : SchemeEnv s α) (out : CompTerm α) :
    branches (Prune.code (source s k) decls env out) = some 1 := by
  induction k generalizing env with
  | zero => simpa only [source,Prune.code,Resolved.embed,generate] using comp_count (s := s) (.pure (.base .unit)) out
  | succ k ih =>
    simp only [source,Prune.code,branches]
    simp [underLambda, Resolved.embed, generate, branches, mono_lookup_count, comp_count, ih]

theorem normalisation_sizes (k : Nat) (decls : Declarations α) (env : SchemeEnv s α) (out : CompTerm α) :
    (normalise (generate decls env (source s k).embed out)).map List.length = some (2^k) ∧
    (normalise (Prune.code (source s k) decls env out)).map List.length = some 1 := by
  exact ⟨(ClauseCount.branches_exact _).trans (original_count k decls env out),
    (ClauseCount.branches_exact _).trans (pruned_count k decls env out)⟩

end Yulang.I144.C692.LambdaChain
