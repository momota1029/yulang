import Yulang.I144PrincipalBranchC691
import Yulang.I144GroundEvidenceC691

/-! Connect the pureable captured value rule to the actual authored
captured-call family. No new pattern is added to the old entry. -/
namespace Yulang.I144.C691.CapturedProof
open C690.Fragment (Program F)
open C691.ValueLet (generalised underLambda generalised_lambda_exact)
open C691.DirectGround (directTest directTest_exact)
open C691.BranchProvenance (lambda_split)
open CommonEffectFormula (Formula SchemeEnv)
open CommonEffectRecursiveGeneration (generate decl₂ ContextRel)
open CommonEffectPresence (fresh₀ fresh₁ lift₂ env₂)
open Core.PresenceGeneration (CompTerm extend)
open Yulang.I141.C675 (eraseZeroUniversals solveClause)
open Yulang.I142.C677 (Input Declarative raw syntaxContext declaredSignatures declaredContext
  external_context_related raw_models_exact142)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectClauses (Clause)
open CommonEffectDeclarationInterpretation (renameAll interpretAll_rename)
open Yulang.I143.C687
open Yulang.I143.C689
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679

abbrev input (uses : List Bool) : Input 1 := CapturedBatch.input uses
abbrev body (uses : List Bool) := (CapturedBatch.tuple uses).embed
abbrev value := CapturedBoth.runAST.embed
abbrev decls (uses : List Bool) := renameAll some (input uses).declarations
abbrev env (uses : List Bool) := syntaxContext (input uses)

def selected (uses : List Bool) : Formula 1 (Option Empty) :=
  underLambda (generalised (decl₂ (decls uses))
    (Yulang.CommonEffectFormula.Scheme.mono fresh₀ :: env₂ (env uses))
    value (body uses) fresh₁) (CompTerm.var none)

def computed (uses : List Bool) : Formula 1 (Option (Option (Option Empty))) :=
  let d := decl₂ (decls uses)
  let γ := Yulang.CommonEffectFormula.Scheme.mono fresh₀ :: env₂ (env uses)
  .existsSlot (.existsSlot (.and (generate (decl₂ d) (env₂ γ) value fresh₀)
    (.and (generate (decl₂ d) (Yulang.CommonEffectFormula.Scheme.mono (CompTerm.pure fresh₀.ty)
        :: env₂ γ) (body uses) fresh₁)
      (Formula.compLe ⟨fresh₁.ty,.join fresh₀.row fresh₁.row⟩ (lift₂ fresh₁)))))

theorem raw_split (uses : List Bool) :
    raw (input uses) = underLambda (.or
      (generalised (decl₂ (decls uses))
        (Yulang.CommonEffectFormula.Scheme.mono fresh₀ :: env₂ (env uses))
        value (body uses) fresh₁) (computed uses)) (CompTerm.var none) := rfl

theorem selected_exact (uses : List Bool) (out : Computation) :
    (selected uses).Holds (extend Empty.elim out) ↔ Declarative (input uses) out := by
  have related : ContextRel (declaredSignatures (input uses)) (decls uses)
      (extend Empty.elim out) (env uses) (declaredContext (input uses)) := by
    refine ⟨?_,external_context_related _ _ _⟩
    unfold decls
    rw [interpretAll_rename]
    rfl
  have same := generalised_lambda_exact (declaredSignatures (input uses)) (decls uses)
    (env uses) (declaredContext (input uses)) value (body uses) (extend Empty.elim out)
    (CompTerm.var none) related rfl (fun _ => C690.LetComposition.lambda_purifies _ _ _)
  exact same.trans (raw_models_exact142 (input uses) out)

def leftCount (uses : List Bool) : Option Nat :=
  (normalise (eraseZeroUniversals (selected uses))).map (·.flatMap solveClause |>.length)

theorem principal_when_checked (uses : List Bool)
    (inside : F (Program.ground (n := n) (input uses)))
    (verified : directTest (input uses) = true) (single : leftCount uses = some 1) :
    ∃ p ∈ (run (Program.ground (n := n) (input uses))).results,
      ∀ out, Declarative (input uses) out ↔ p.Up () out := by
  obtain ⟨cs,norm,good⟩ := (directTest_exact _).mp verified
  have split := norm
  unfold DirectGround.RawPacket at split
  rw [raw_split] at split
  obtain ⟨left,right,leftNorm,_,whole⟩ := lambda_split _ _ _ _ split
  change normalise (eraseZeroUniversals (selected uses)) = some left at leftNorm
  have len : (left.flatMap solveClause).length = 1 := by
    unfold leftCount at single
    rw [leftNorm] at single
    exact Option.some.inj single
  obtain ⟨a,one⟩ := List.length_eq_one_iff.mp len
  exact C691.PrincipalBranch.selected_principal _ inside (CapturedBatch.admissible _) cs left right
    norm good whole (selected uses) leftNorm (selected_exact uses)
    ⟨_,CapturedBatch.all_uses Common.rowEmpty uses⟩ a one

end Yulang.I144.C691.CapturedProof
