import Yulang.I146AffineSubstitutionC699

/-! Operational guard on one already structurally identified monomorphic
application. Captured poly lets still store closures, but supplied
ordinary lambda arguments are not silently polymorphized. -/
namespace Yulang.I146.C699.Local.Monomorphic.Run

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Higher (Val State ClosePolicy addCall newFormal closeFormal onlyLocalProgress)

def mayInline (body : Resolved s) : Val n s → Bool
  | .code _ => true
  | .closure _ _ _ => once 0 body

mutual
  def evaluate (ds : Declarations Empty) (policy : ClosePolicy n) :
      Nat → List (Val n s) → Resolved s → State n → Option (Val n s × State n)
    | 0,_,_,_ => none
    | fuel+1,env,term,st =>
      match term with
      | .var i => do return ((← env[i]?),st)
      | .lit b => some (.code (.pure (.base b)),st)
      | .emptyRecord => some (.code (.pure .exactEmpty),st)
      | .lam b => some (.closure st.serial b env,{st with serial := st.serial+1, pending := st.serial :: st.pending})
      | .letE a b => do
        if !Yulang.I144.C693.GenericFamily.pureValue a then none else
          let (x,i) ← evaluate ds policy fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match reify ds policy fuel x i with
              | some (_,changed) => if onlyLocalProgress i changed then changed else i
              | none => i
          evaluate ds policy fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← evaluate ds policy fuel env a st
        let (arg,j) ← evaluate ds policy fuel env b i
        match fn with
        | .closure key body cap => do
          if mayInline body arg then
            let (value,done) ← evaluate ds policy fuel (arg::cap) body j
            return (value,done.discharge key)
          else none
        | .code typed =>
          let (argument,k) ← reify ds policy fuel arg j
          let (result,l) ← addCall typed argument k
          return (.code result,l)
      | .pair a b => do
        let (vx,i) ← evaluate ds policy fuel env a st
        let (x,j) ← reify ds policy fuel vx i
        let (vy,k) ← evaluate ds policy fuel env b j
        let (y,l) ← reify ds policy fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← evaluate ds policy fuel env a st
        let (x,j) ← reify ds policy fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← evaluate ds policy fuel env a st
        let (x,j) ← reify ds policy fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .variant tag a => do
        let (v,i) ← evaluate ds policy fuel env a st
        let (x,j) ← reify ds policy fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← evaluate ds policy fuel env a st
        let (x,j) ← reify ds policy fuel v i
        let d ← ds[op]?
        return (.code (← Yulang.I146.C698.Shared.Assembly.Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def reify (ds : Declarations Empty) (policy : ClosePolicy n) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let ((slot,arg),i) := newFormal st
        let (v,j) ← evaluate ds policy fuel (.code arg :: env) b i
        let (out,k) ← reify ds policy fuel v j
        closeFormal policy slot key out k
  termination_by structural fuel _ _ => fuel
end

def draftWith (policy : ClosePolicy n) (input : Input s) : Option (Draft n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Yulang.I146.C698.Shared.Assembly.Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← evaluate input.declarations policy budget (.code (.var (.param .argument)) :: captured)
      body ⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩
    let (code,done) ← reify input.declarations policy budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      Yulang.I146.C698.Shared.Assembly.Higher.finish code done.internal
    else none
  | _ => none


end Yulang.I146.C699.Local.Monomorphic.Run

namespace Yulang.I146.C699.Local.Monomorphic

open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port selectedDraft)

def restrictedDraft : Program s n → Option (Draft n)
  | .family i => selectedDraft i.table i.ast
  | .ground i => (Yulang.I146.C698.Shared.Assembly.Ground.draft i).orElse (fun _ =>
      Run.draftWith Yulang.I146.C699.Local.closeWithValue i)

def restrictedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← restrictedDraft i
  checked d.allowed d.code

end Yulang.I146.C699.Local.Monomorphic
