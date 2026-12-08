import Yulang.I144ExtremalPrivateSlotsC693

/-! A certified handler under one representative local assignment suffices
when each private binder actually used by its arm has assignment-stable type.
The independent declarative rule remains universally quantified. -/
namespace Yulang.I144.C693.GenericFamily
open C690.FamilySemantics (le_trans)
open C690.HandlerComposition (joinArms operation return_transport operation_transport residual_mono)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation Permission)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)} {Γ : Decoder n s E}

def defaultLocals (r : Decl n) : Fin r.locals → Common.Ty := fun _ => .bottom

structure ArmCertificate (table : List (Decl n)) (r : Decl n) (arm : Resolved s) where
  assignment : Fin r.locals → Common.Ty
  transfer : ∀ v Γ input locals out,
    Typing (semantics table v) (operation Γ (r.interpret v) assignment input) arm.embed out →
    Typing (semantics table v) (operation Γ (r.interpret v) locals input) arm.embed out

def stableCertificate (r : Decl n) (c : Resolved s)
    (keep : MaskedScope.uses (stableUse r) c = true) : ArmCertificate table r c :=
  ⟨defaultLocals r,fun v Γ input locals out h =>
    (MaskedScope.transport _ c _ _ (stableUse r) keep
      (stable_operation_context (table := table) r v (defaultLocals r) locals Γ input) out).mp h⟩

def extremalCertificate (r : Decl n) (c : Resolved s)
    (keep : MaskedScope.uses (dominanceUse r c) c = true) : ArmCertificate table r c :=
  ⟨sample r c,fun v Γ input locals out h =>
    let refined := C690.CaptureTransport.typing_refines h
      (hybrid_refines (semantics table v) Γ r v c input locals)
    (MaskedScope.transport _ c _ _ (dominanceUse r c) keep
      (hybrid_agrees (semantics table v) Γ r v c input locals) out).mp refined⟩

def certifiedHandler {c : Resolved s} (perm : Permission) (op : Nat) (r : Decl n)
    (atOp : table[op]? = some r) (cert : ArmCertificate table r c)
    (permitted : perm.allows r.key = true)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed) :
    Packet table E Γ (.handler perm op a b c.embed) :=
  ⟨act.Param × ret.Param × arm.Param,
   fun v e w =>
     let input := act.read v e w.1
     act.check v e w.1 ∧ ret.check v (retEnv input e) w.2.1 ∧ arm.check v (opEnv r v cert.assignment input e) w.2.2,
   fun v e w =>
     let input := act.read v e w.1
     joinArms (r.interpret v) input
       (ret.read v (retEnv input e) w.2.1) (arm.read v (opEnv r v cert.assignment input e) w.2.2),
   by
     intro v e out
     let S := semantics table v
     let localCtx := Γ v e
     let d := r.interpret v
     let hit := lookup v op r atOp
     constructor
     · intro h
       obtain ⟨d₀,found,_,oldA,oldR,ta,tr,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
       obtain rfl := Option.some.inj (found.symm.trans hit)
       obtain ⟨u,hok,below⟩ := (act.exact v e oldA).mp ta
       let input := act.read v e u
       have retSized := C690.CaptureTransport.typing_refines tr (return_transport localCtx input oldA below)
       have retModel := ret.exact v (retEnv input e) oldR
       obtain ⟨w,rok,rdown⟩ := retModel.mp retSized
       let locals := cert.assignment
       obtain ⟨oldO,to,value,row⟩ := arms locals
       have opSized := C690.CaptureTransport.typing_refines to (operation_transport localCtx d locals input oldA below)
       have opModel := arm.exact v (opEnv r v cert.assignment input e) oldO
       obtain ⟨z,ook,odown⟩ := opModel.mp opSized
       refine ⟨(u,w,z),⟨hok,rok,ook⟩,
         le_trans _ (joinArms d oldA oldR oldO) _ ?_ ⟨value,row⟩⟩
       exact ⟨Common.common_union_mono rdown.1 odown.1,fun p ev => ev.elim
         (fun h => Or.inl (residual_mono _ _ _ below.2 p h))
         (fun h => Or.inr (h.elim (fun x => Or.inl (rdown.2 p x)) (fun y => Or.inr (odown.2 p y))))⟩
     · rintro ⟨⟨u,w,z⟩,⟨ha,hr,ho⟩,bounds⟩
       let input := act.read v e u
       let retOut := ret.read v (retEnv input e) w
       let opOut := arm.read v (opEnv r v cert.assignment input e) z
       have aT := (act.exact v e input).mpr ⟨u,ha,comp_refl _⟩
       have rT := (ret.exact v (retEnv input e) retOut).mpr ⟨w,hr,comp_refl _⟩
       apply (Typing.handler_iff _ _ _ _ _ _ _ _).mpr
       refine ⟨d,hit,permitted,input,retOut,aT,rT,?_⟩
       intro locals
       have oT := (arm.exact v (opEnv r v cert.assignment input e) opOut).mpr ⟨z,ho,comp_refl _⟩
       exact ⟨opOut,cert.transfer v localCtx input locals opOut oT,bounds.1,bounds.2⟩⟩

end Yulang.I144.C693.GenericFamily
