import Yulang.I143FullySharedResume681

/-! Alter only the declaration's response, adding one alternating
arrow. The positive typing derivation is independent of inference.
This control is outside both newly certified source patterns. -/
namespace Yulang.I143.C681.DeeperBoundary

open Yulang.I143.C679
open Yulang.I143.C680
open FreeAxisFamily (localTy boolTy unitTy ar row retTy action residual_empty)
open LetEta (comp_refl pure)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input Declarative infer)

def decl : Declaration Empty :=
  ⟨2,31,[],localTy 0,ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) (localTy 1)⟩

def signature := CommonEffectDeclarationInterpretation.interpret Empty.elim decl

def actual : Input 1 :=
  ⟨[decl],[],.handler .all 0
    (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)⟩

private theorem action_typed :
    Typing [signature] ([] : List (Binding 1))
      (.letE (.request 0 (.lit .bool)) (.lit .unit)) (action 31) := by
  let ls : Fin signature.locals → Common.Ty := fun _ => boolTy
  refine .letComputed (a := (signature.output ls,row 31)) (b := pure unitTy)
    ?_ (.lit (comp_refl _)) ?_
  · refine .request (signature := signature) (locals := ls) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
    intro o member
    exact member.elim False.elim (fun h => h.elim id False.elim)
  · exact ⟨Common.subtype_refl _,fun _ h => h.elim id False.elim⟩

theorem typed : Declarative actual (.top,Common.rowEmpty) := by
  change Typing [signature] ([] : List (Binding 1))
    (.handler .all 0 (.letE (.request 0 (.lit .bool)) (.lit .unit))
      (.lam (.lit .unit)) (.var 1)) (.top,Common.rowEmpty)
  let operated (ls : Fin signature.locals → Common.Ty) :=
    pure (Comp.arrow Common.model (pure (signature.output ls)) (action 31))
  refine .handler (signature := signature) (operated := operated) rfl rfl action_typed
    (.lam (a := pure .top) (b := (unitTy,row 31))
      (.lit ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩) (comp_refl (pure (retTy 31)))) ?_ ?_ ?_
  · intro ls
    exact .var rfl (.mono (comp_refl _))
  · intro ls
    exact CommonEffectTypeNormalisation.subtype_top _
  · intro ls o h
    rcases h with closed | returned | selected
    · exact False.elim (residual_empty 31 o closed)
    · exact returned.elim
    · exact selected.elim

#guard (infer actual).residual.isSome
#guard (FullySharedResume.resume actual).residual.isSome
#guard (FullySharedResume.resume actual).alternatives.isEmpty

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 18000000 in
theorem no_alternative : (FullySharedResume.resume actual).alternatives.isEmpty = true := by cbv

theorem still_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => FullySharedResume.resume) := by
  intro contract
  have acceptable : actual.Admissible := ⟨rfl,by simp [actual,decl]⟩
  obtain ⟨a,found,_,_,_⟩ := contract _ actual acceptable _ typed
  rw [List.isEmpty_iff.mp no_alternative] at found
  exact List.not_mem_nil found

end Yulang.I143.C681.DeeperBoundary

#print axioms Yulang.I143.C681.DeeperBoundary.typed
#print axioms Yulang.I143.C681.DeeperBoundary.no_alternative
#print axioms Yulang.I143.C681.DeeperBoundary.still_not_complete
