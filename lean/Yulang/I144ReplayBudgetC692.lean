import Yulang.I144LambdaChainC692
import Yulang.I144NestedClosedC692

/-! A preallocation guard. It never asserts that the selected world is
empty. At/below the budget the original replay is called unmodified.
The budget is on clauses, not on total complexity or source membership. -/
namespace Yulang.I144.C692.ReplayBudget
open C690.Fragment (Program)
open C690.Interface (Typed)
open Yulang.I143.C689
open Yulang.I141.C675 (eraseZeroUniversals)
open Core.PresenceGeneration (TyTerm)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectRequestGeneration (Computation)

def size {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty) :=
  ClauseCount.branches (eraseZeroUniversals (FamilyResidual.specialize p v))

def bounded {i : SymbolicEntry.Input n} (limit : Nat) (p : FamilyResidual.Packet i)
    (v : Fin n → TyTerm Empty) : FamilyReplay.View (s := s) i v :=
  match size p v with
  | some count => if count ≤ limit then FamilyReplay.replayPacket p v else .pending p
  | none => .pending p

theorem size_exact {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty) :
    (normalise (eraseZeroUniversals (FamilyResidual.specialize p v))).map List.length = size p v :=
  ClauseCount.branches_exact _

theorem within {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty)
    (count limit : Nat) (h : size p v = some count) (ok : count ≤ limit) :
    bounded (s := s) limit p v = FamilyReplay.replayPacket p v := by simp [bounded,h,ok]

theorem over {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i) (v : Fin n → TyTerm Empty)
    (count limit : Nat) (h : size p v = some count) (overLimit : limit < count) :
    bounded (s := s) limit p v = .pending p := by
  simp [bounded,h,Nat.not_le_of_lt overLimit]

theorem cannot_count {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i)
    (v : Fin n → TyTerm Empty) (limit : Nat) (h : size p v = none) :
    bounded (s := s) limit p v = .pending p := by simp [bounded,h]

theorem pending_preserves {i : SymbolicEntry.Input n} (p : FamilyResidual.Packet i) (v : Fin n → Common.Ty) (out : Computation) :
    p.formula.Holds (FamilyResidual.assignment v out) ↔ Typed (Program.family (s := s) i) v out :=
  p.exact v out

open NestedClosed (HasExactly selectedInput one_local)
open FamilyReceipts (boolVal)
open FamilyModelControls (nestedPlan)

theorem nested_original_one_budget :
    bounded (s := 1) 1 nestedPlan boolVal = .pending nestedPlan :=
  over nestedPlan boolVal 4 1 ClauseCount.nested_original_count (by decide)

theorem nested_pruned_one_budget :
    HasExactly (bounded (s := 1) 1 (Prune.packet selectedInput) boolVal) :=
  Eq.mpr (congrArg HasExactly
      (within (s := 1) (Prune.packet selectedInput) boolVal 1 1 ClauseCount.nested_pruned_count (by decide)))
    one_local

end Yulang.I144.C692.ReplayBudget
