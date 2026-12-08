import Yulang.I144RelayHandlerControlsC693
import Yulang.I144TinyClosedC692

/-! Re-run the certified finite clause engine only after the actual broad
family entry returned a guarded plan and a closed valuation was selected.
A partial solver does not negatively decide an unsupported valuation. -/
namespace Yulang.I144.C693.GenericFamily.Selected
open Yulang.I144.C692
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C689

inductive Result (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) (s : Nat) where
  | unchanged (before : Structural.View (Program.family (s := s) i))
  | tried (p : Root i) (view : FamilyReplay.View (s := s) i v)

def after (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) :
    View (Program.family (s := s) i) → Result i v s
  | .old prev => .unchanged prev
  | .guarded _ p => .tried p (FamilyReplay.replayPacket (Prune.packet i) v)

def runSelected (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) : Result i v s :=
  after i v (run (Program.family (s := s) i))

theorem actual_selected (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty) (p : Root i)
    (actual : run (Program.family (s := s) i) = .guarded i p) :
    runSelected (s := s) i v = .tried p (FamilyReplay.replayPacket (Prune.packet i) v) := by
  simp only [runSelected,actual,after]

theorem model_alignment (i : SymbolicEntry.Input n) (p : Root i) (v : Fin n → TyTerm Empty) (out : Computation) :
    ((FamilyResidual.specialize (Prune.packet i) v).Holds (Core.PresenceGeneration.extend Empty.elim out)) ↔
      (scheme (s := s) i p).Up (FamilyResidual.semanticValuation v) out :=
  (FamilyResidual.specialized_exact (s := s) (Prune.packet i) v out).trans (plan_exact i p _ _)

theorem chosen_empty_is_local (i : SymbolicEntry.Input n) (v : Fin n → TyTerm Empty)
    (p : Root i) (no : ∀ out, ¬ Typed (Program.family (s := s) i) (FamilyResidual.semanticValuation v) out)
    (out : Computation) : ¬ (scheme (s := s) i p).Up (FamilyResidual.semanticValuation v) out :=
  fun supplied => no out ((plan_exact i p _ _).mpr supplied)

open FamilyReceipts (tiny tinyProgram tinyPacket boolVal)
open DirectFamilyCertificate (Generates)

theorem tiny_uses_same_generated_packet (b : Inference.Base) : Prune.packet (tiny b) = tinyPacket b := by
  cases b <;> rfl

def tinyPlan (b : Inference.Base) : Root (tiny b) :=
  (compile [] (tiny b).ast).get (by cases b <;> rfl)

theorem tiny_actual_guarded (b : Inference.Base) :
    run (tinyProgram b) = .guarded (tiny b) (tinyPlan b) := by cases b <;> rfl

def actualGood := runSelected (s := 1) (tiny .unit) boolVal
def actualBad := runSelected (s := 1) (tiny .int) boolVal

theorem actual_good_world_principal :
    ∃ a, ∃ p : Root (tiny .unit), ∃ view : FamilyReplay.View (s := 1) (tiny .unit) boolVal,
      actualGood = .tried p view ∧ view.alternatives = [a] ∧
      ∀ out, Typed (tinyProgram .unit) (FamilyResidual.semanticValuation boolVal) out ↔ Generates a out := by
  have selected := actual_selected (s := 1) (tiny .unit) boolVal (tinyPlan .unit) (tiny_actual_guarded .unit)
  have normal := TinyClosed.chosen_boundary .unit
  rw [tiny_uses_same_generated_packet,← normal] at selected
  obtain ⟨a,results,exact⟩ := TinyClosed.actual_tiny_principal
  exact ⟨a,tinyPlan .unit,TinyClosed.chosenTiny .unit,selected,results,exact⟩

theorem actual_bad_world_empty :
    ∃ p : Root (tiny .int), ∃ view : FamilyReplay.View (s := 1) (tiny .int) boolVal,
      actualBad = .tried p view ∧ view.label = "empty here" ∧
      ∀ out, ¬ Typed (tinyProgram .int) (FamilyResidual.semanticValuation boolVal) out := by
  have selected := actual_selected (s := 1) (tiny .int) boolVal (tinyPlan .int) (tiny_actual_guarded .int)
  have normal := TinyClosed.chosen_boundary .int
  rw [tiny_uses_same_generated_packet,← normal] at selected
  exact ⟨tinyPlan .int,TinyClosed.chosenTiny .int,selected,TinyClosed.actual_tiny_mutation_empty,
    TinyClosed.wrong_payload_no_result⟩

end Yulang.I144.C693.GenericFamily.Selected
