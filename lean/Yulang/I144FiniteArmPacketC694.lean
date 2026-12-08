import Yulang.I144ArmCommonTargetC694

namespace Yulang.I144.C694.FiniteCover
open C693.GenericFamily
open C690.HandlerComposition (operation returns return_transport operation_transport residual_mono)
open C690.FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Typing)
open CommonEffectOutputWeakening (typing_weaken)
open CommonEffectRequestGeneration (Computation Permission)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I141.C675 (Resolved)

structure Parameters (A R U : Type) (samples : Nat) where
  act : A
  ret : R
  target : Computation
  arm : Fin samples → U

theorem frame_refines (d : CommonEffectRecursiveSource.SemanticSignature) (a a' r r' : Computation)
    (ha : Comp.le Common.model a' a) (hr : Comp.le Common.model r' r) :
    Comp.le Common.model (frame d a' r') (frame d a r) :=
  ⟨hr.1,fun k h => h.elim (fun q => Or.inl (residual_mono _ _ _ ha.2 k q))
      (fun q => Or.inr (hr.2 k q))⟩

variable {table : List (Decl n)} {Γ : Decoder n s E}

def sampleHandler {c : Resolved s} (perm : Permission) (op : Nat) (r : Decl n)
    (atOp : table[op]? = some r) (cover : Cover table r c)
    (allowed : perm.allows r.key = true)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed) :
    Packet table E Γ (.handler perm op a b c.embed) :=
  ⟨Parameters act.Param ret.Param arm.Param (cover.count+1),
   fun v e w =>
     let input := act.read v e w.act
     let retOut := ret.read v (retEnv input e) w.ret
     act.check v e w.act ∧ ret.check v (retEnv input e) w.ret ∧
     Comp.le Common.model (frame (r.interpret v) input retOut) w.target ∧
       ∀ j, arm.check v (opEnv r v (cover.sample j) input e) (w.arm j) ∧
         Comp.le Common.model (arm.read v (opEnv r v (cover.sample j) input e) (w.arm j)) w.target,
   fun _ _ w => w.target,
   by
     intro v e out
     let S := semantics table v
     let env := Γ v e
     let d := r.interpret v
     have found := lookup v op r atOp
     have exact := handler_common_target S env perm op a b c.embed d out found allowed
     constructor
     · intro typed
       obtain ⟨oldA,oldR,ta,tr,frameBound,allArms⟩ := exact.mp typed
       obtain ⟨u,ready,low⟩ := (act.exact v e oldA).mp ta
       let input := act.read v e u
       have narrower := C690.CaptureTransport.typing_refines tr (return_transport env input oldA low)
       obtain ⟨y,ok,retLow⟩ := (ret.exact v (retEnv input e) oldR).mp narrower
       let retOut := ret.read v (retEnv input e) y
       have covers (j : Fin (cover.count+1)) :
           ∃ w, arm.check v (opEnv r v (cover.sample j) input e) w ∧
             Comp.le Common.model (arm.read v (opEnv r v (cover.sample j) input e) w) out := by
         have oldArm := allArms (cover.sample j)
         have smaller := C690.CaptureTransport.typing_refines oldArm
           (operation_transport env d (cover.sample j) input oldA low)
         exact (arm.exact v (opEnv r v (cover.sample j) input e) out).mp smaller
       classical
       let witnesses (j : Fin (cover.count+1)) := Classical.choose (covers j)
       exact ⟨⟨u,y,out,witnesses⟩,
         ⟨ready,ok,le_trans _ (frame d oldA oldR) _ (frame_refines d oldA input oldR retOut low retLow)
           frameBound,fun j => Classical.choose_spec (covers j)⟩,comp_refl _⟩
     · rintro ⟨w,⟨ready,ok,frameBound,all⟩,le⟩
       let input := act.read v e w.act
       let retOut := ret.read v (retEnv input e) w.ret
       have actT := (act.exact v e input).mpr ⟨w.act,ready,comp_refl _⟩
       have retT := (ret.exact v (retEnv input e) retOut).mpr ⟨w.ret,ok,comp_refl _⟩
       have fullArms := (cover.iff_all v env input w.target).mp (fun j =>
          (arm.exact v (opEnv r v (cover.sample j) input e) w.target).mpr
            ⟨w.arm j,(all j).1,(all j).2⟩)
       have targetT := (handler_common_target S env perm op a b c.embed d w.target found allowed).mpr
         ⟨input,retOut,actT,retT,frameBound,fullArms⟩
       exact typing_weaken targetT out le⟩

end Yulang.I144.C694.FiniteCover
