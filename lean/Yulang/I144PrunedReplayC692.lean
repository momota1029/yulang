import Yulang.I144GeneralizationPruneC692

namespace Yulang.I144.C692.Prune
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (CompTerm TyTerm extend_none)
open CommonEffectRecursiveGeneration (ContextRel EnvRel)
open Yulang.I143.C689

def packet (i : SymbolicEntry.Input n) : FamilyResidual.Packet i :=
  ⟨code i.ast (FamilyResidual.sourceTable i.table) [] (CompTerm.var none),fun v out => by
    have good : ContextRel (scopes := 1) (SymbolicTyping.semantics i.table v)
        (FamilyResidual.sourceTable i.table) (FamilyResidual.assignment v out) [] [] :=
      ⟨FamilyResidual.interpret_table v out i.table,EnvRel.nil _ _⟩
    change _ ↔ CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed out
    simpa only [CompTerm.eval_var,FamilyResidual.assignment,extend_none] using
      code_exact i.ast _ _ [] [] _ (CompTerm.var none) good⟩

theorem same_models (i : SymbolicEntry.Input n) (actual : FamilyResidual.Packet i)
    (v : Fin n → Common.Ty) (out : Computation) :
    ((packet i).formula.Holds (FamilyResidual.assignment v out)) ↔
      actual.formula.Holds (FamilyResidual.assignment v out) :=
  ((packet i).exact v out).trans (actual.exact v out).symm

def optimize (i : SymbolicEntry.Input n) :
    FamilyReplay.Outcome (Program.family (s := s) i) → FamilyReplay.Outcome (Program.family (s := s) i)
  | .inherited prev => .inherited prev
  | .residual _ _ => .residual i (packet i)

theorem actual_optimized_nested :
    optimize EscapeControls.twoLetsInput (FamilyReplay.candidate EscapeControls.twoLets) =
      .residual EscapeControls.twoLetsInput (packet EscapeControls.twoLetsInput) := rfl

theorem actual_nested_model_same (v : Fin 1 → Common.Ty) (out : Computation) :
    (packet EscapeControls.twoLetsInput).formula.Holds (FamilyResidual.assignment v out) ↔
      FamilyModelControls.nestedPlan.formula.Holds (FamilyResidual.assignment v out) :=
  same_models _ _ _ _

end Yulang.I144.C692.Prune
