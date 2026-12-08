import Yulang.I144NestedFiniteArmC695

namespace Yulang.I144.C695.Shadow
open C693.GenericFamily
open C694.ProductCover (evalAt OutputView)
open C694.FiniteCover (frame frame_refines handler_common_target)
open C694.ProjectionPath (Least)
open C690.HandlerComposition (operation returns return_transport)
open C690.FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Binding Typing)
open CommonEffectOutputWeakening (typing_weaken)
open CommonEffectRequestGeneration (Computation Permission)
open Core.PresenceGeneration (Comp TyTerm)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)

structure Readout (r : Decl n) (arm : Resolved s) where
  type : TyTerm (Empty ⊕ Fin r.locals)
  models : ∀ (table : List (Decl n)) (v : Fin n → Common.Ty) (Γ : List (Binding s))
    (input : Computation) (locals : Fin r.locals → Common.Ty),
    Least (semantics table v) (operation Γ (r.interpret v) locals input) arm.embed (pure (evalAt type locals))

def read (r : Decl n) (arm : Resolved s) : Option (Readout r arm) :=
  match eq : r.arg with
  | .authored t =>
    (C694.ProductCover.read t arm).map fun pack =>
      ⟨pack.1,fun table v Γ act l =>
        pack.2.meaning (semantics table v) (operation Γ (r.interpret v) l act) l
          (by simp [operation,Decl.interpret,eq,Centre.eval,evalAt])⟩
  | _ => none

def obligation (r : Decl n) (readout : Readout r arm) (target : Computation) : Prop :=
  ∀ l, Common.Subtype (evalAt readout.type l) target.1

theorem obligation_exact {arm : Resolved s} (r : Decl n) (readout : Readout r arm) (S : List (Decl n))
    (v : Fin n → Common.Ty) (Γ : List (Binding s)) (input target : Computation) :
    obligation r readout target ↔
      ∀ l, Typing (semantics S v) (operation Γ (r.interpret v) l input) arm.embed target := by
  constructor
  · intro each l
    exact (readout.models S v Γ input l target).mpr ⟨each l,Common.rowEmpty_le _⟩
  · intro each l
    exact ((readout.models S v Γ input l target).mp (each l)).1

structure Witnesses (A R : Type) where
  act : A
  ret : R
  output : Computation

variable {table : List (Decl n)} {Γ : Decoder n s E}

def pendingHandler {c : Resolved s} (perm : Permission) (op : Nat) (r : Decl n)
    (atOp : table[op]? = some r) (obs : Readout r c)
    (allowed : perm.allows r.key = true)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b) :
    Packet table E Γ (.handler perm op a b c.embed) :=
  ⟨Witnesses act.Param ret.Param,
   fun v e w =>
     let input := act.read v e w.act
     let returned := ret.read v (retEnv input e) w.ret
     act.check v e w.act ∧ ret.check v (retEnv input e) w.ret ∧
       Comp.le Common.model (frame (r.interpret v) input returned) w.output ∧ obligation r obs w.output,
   fun _ _ w => w.output,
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
       exact ⟨⟨u,y,out⟩,
         ⟨ready,ok,le_trans _ (frame d oldA oldR) _ (frame_refines d oldA input oldR retOut low retLow)
           frameBound,(obligation_exact r obs table v env oldA out).mpr allArms⟩,comp_refl _⟩
     · rintro ⟨w,⟨ready,ok,frameBound,all⟩,le⟩
       let input := act.read v e w.act
       let retOut := ret.read v (retEnv input e) w.ret
       have actT := (act.exact v e input).mpr ⟨w.act,ready,comp_refl _⟩
       have retT := (ret.exact v (retEnv input e) retOut).mpr ⟨w.ret,ok,comp_refl _⟩
       have fullArms := (obligation_exact r obs table v env input w.output).mp all
       have targetT := (handler_common_target S env perm op a b c.embed d w.output found allowed).mpr
         ⟨input,retOut,actT,retT,frameBound,fullArms⟩
       exact typing_weaken targetT out le⟩

end Yulang.I144.C695.Shadow
