import Yulang.I144FamilyReceiptsC692

namespace Yulang.I144.C692.NestedClosed
open C690.Interface (Typed)
open C690.Fragment (Program)
open FamilyReceipts
open DirectFamilyCertificate (Generates one_replay_scheme)
open FamilyResidual (semanticValuation)
open C690.ValuationObstruction (positive)
abbrev selectedInput := EscapeControls.twoLetsInput
abbrev selectedProgram := EscapeControls.twoLets

theorem at_bool_inhabited :
    ∃ out, Typed (Program.family (s := 1) selectedInput) (semanticValuation boolVal) out :=
  EscapeControls.two_lets_typed

theorem one_local :
    ∃ a, (FamilyReplay.replayPacket (s := 1) (Prune.packet selectedInput) boolVal).alternatives = [a] ∧
      ∀ out, Typed (Program.family (s := 1) selectedInput) (semanticValuation boolVal) out ↔ Generates a out :=
  one_replay_scheme (i := selectedInput) (s := 1) (Prune.packet selectedInput) boolVal
    nestedClause nested_actual_clause nested_clause_certified nested_pool_nonsplitting at_bool_inhabited

def actualNested : FamilyReplay.View (s := 1) selectedInput boolVal :=
  FamilyReplay.replay selectedInput boolVal (Prune.optimize selectedInput (FamilyReplay.candidate selectedProgram))

theorem replay_after_optimization (i : Yulang.I143.C689.SymbolicEntry.Input n)
    (v : Fin n → Core.PresenceGeneration.TyTerm Empty)
    (before : FamilyReplay.Outcome (Program.family (s := s) i))
    (p : FamilyResidual.Packet i) (original : before = .residual i p) :
    FamilyReplay.replay i v (Prune.optimize i before) = FamilyReplay.replayPacket (s := s) (Prune.packet i) v := by
  subst before
  rfl

theorem actual_boundary :
    actualNested = FamilyReplay.replayPacket (s := 1) (Prune.packet selectedInput) boolVal :=
  replay_after_optimization selectedInput boolVal (FamilyReplay.candidate selectedProgram)
    FamilyModelControls.nestedPlan FamilyModelControls.actual_nested_residual

def HasExactly (view : FamilyReplay.View (s := 1) selectedInput boolVal) : Prop :=
  ∃ a, view.alternatives = [a] ∧
    ∀ out, Typed (Program.family (s := 1) selectedInput) (semanticValuation boolVal) out ↔ Generates a out

theorem actual_principal : HasExactly actualNested :=
  Eq.mpr (congrArg HasExactly actual_boundary) one_local

end Yulang.I144.C692.NestedClosed
