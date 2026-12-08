import Yulang.I144FamilyReceiptsC692

/-! Two source-level controls for chosen finite replay. The wrong request
payload is empty in this world; selecting a closed valuation is explicit. -/
namespace Yulang.I144.C692.TinyClosed
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C687
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open FamilyReceipts
open DirectFamilyCertificate (Generates one_replay_scheme replay_empty_of_no_typing)
open FamilyResidual (semanticValuation)

theorem actual_tiny (b : Inference.Base) :
    FamilyReplay.candidate (tinyProgram b) = .residual (tiny b) (tinyPacket b) := by cases b <;> rfl

def chosenTiny (b : Inference.Base) : FamilyReplay.View (s := 1) (tiny b) boolVal :=
  FamilyReplay.replay (s := 1) (tiny b) boolVal (FamilyReplay.candidate (tinyProgram b))

theorem replay_actual (i : SymbolicEntry.Input n) (v : Fin n → Core.PresenceGeneration.TyTerm Empty)
    (r : FamilyReplay.Outcome (Program.family (s := s) i)) (p : FamilyResidual.Packet i)
    (h : r = .residual i p) :
    FamilyReplay.replay i v r = FamilyReplay.replayPacket (s := s) p v := by
  subst r
  rfl

theorem chosen_boundary (b : Inference.Base) :
    chosenTiny b = FamilyReplay.replayPacket (s := 1) (tinyPacket b) boolVal :=
  replay_actual (tiny b) boolVal (FamilyReplay.candidate (tinyProgram b)) (tinyPacket b) (actual_tiny b)

theorem tiny_good_typable :
    ∃ out, Typed (Program.family (s := 1) (tiny .unit)) (semanticValuation boolVal) out := by
  let S := SymbolicTyping.semantics (tiny .unit).table (semanticValuation boolVal)
  let w := FixedSend.requested 71 (.base .bool)
  have request : Typing (scopes := 1) S [] (.request 0 (.lit .unit)) w := FixedSend.action_typed _ _
  have fn : Typing (scopes := 1) S [] (.lam (.var 0)) (pure (Core.PresenceGeneration.Comp.arrow Common.model w w)) :=
    (C690.BindingConstructors.identity_scheme _ _ _).mpr ⟨w,comp_refl _⟩
  exact ⟨w,.app fn request ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩⟩

def HasExactly (view : FamilyReplay.View (s := 1) (tiny .unit) boolVal) : Prop :=
  ∃ a, view.alternatives = [a] ∧
    ∀ out, Typed (Program.family (s := 1) (tiny .unit)) (semanticValuation boolVal) out ↔ Generates a out

theorem actual_tiny_principal : HasExactly (chosenTiny .unit) :=
  Eq.mpr (congrArg HasExactly (chosen_boundary .unit))
    (one_replay_scheme (s := 1) (i := tiny .unit) (tinyPacket .unit) boolVal tinyGoodClause
      tiny_good_actual_clause tiny_good_certified tiny_good_nonsplitting tiny_good_typable)

theorem wrong_payload_no_result (out : Computation) :
    ¬ Typed (Program.family (s := 1) (tiny .int)) (semanticValuation boolVal) out := by
  let S := SymbolicTyping.semantics (tiny .int).table (semanticValuation boolVal)
  intro typed
  change Typing S [] (.app (.lam (.var 0)) (.request 0 (.lit .int))) out at typed
  obtain ⟨arg,_,_,_,request,_⟩ := (Typing.app_iff _ _ _ _ _).mp typed
  obtain ⟨decl,occurs,_,_,payload,_,_⟩ := (Typing.request_iff _ _ _ _ arg).mp request
  have same : S[0]? = some (FixedSend.sig 71 (.base .bool)) := rfl
  rw [same] at occurs
  obtain rfl := Option.some.inj occurs.symm
  have impossible : Common.Subtype (.base .int) (.base .unit) :=
    ((Typing.lit_iff _ _ _ _).mp payload).1
  exact (by decide : Inference.Base.int ≠ .unit) ((BaseOrder.base_iff _ _).mp impossible)

theorem actual_tiny_mutation_empty : (chosenTiny .int).label = "empty here" := by
  have h := congrArg (fun v : FamilyReplay.View (s := 1) (tiny .int) boolVal => v.label) (chosen_boundary .int)
  exact h.trans (replay_empty_of_no_typing (s := 1) (i := tiny .int) (tinyPacket .int) boolVal [tinyBadClause]
    tiny_bad_actual_clause (by simp [tiny_bad_certified]) wrong_payload_no_result)

end Yulang.I144.C692.TinyClosed
