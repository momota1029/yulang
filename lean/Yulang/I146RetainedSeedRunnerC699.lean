import Yulang.I146NormalizedGroundReadbackC699
import Yulang.I146GuardedLedgerConservationC699

/-! A separate experimental close strategy for an outward-referenced
raw formal without owned calls. The closure and its outward call
clauses keep the exact same formal seed. -/
namespace Yulang.I146.C699.Local.Seed

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C699.Local (owned withheld noDemandMentions Demand localKey)
open Yulang.I145.C697.Surface (checkTy)
open Monomorphic.Run (mayInline)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Higher (Val State ClosePolicy addCall newFormal closeFormal onlyLocalProgress)

def unclippedArrow (slot : Nat) (body : Code n) : Code n :=
  let seed := localKey (n := n) slot
  .pure (.arrow (.var seed) (.var seed) body.ty body.row)

def closeSeed (policy : ClosePolicy n) (slot ticket : Nat) (body : Code n)
    (st : State n) : Option (Code n × State n) := do
  let head :: rest := st.active | none
  if head != slot then none else
    let here := owned slot st.localDemands
    let remaining := withheld slot st.localDemands
    if noDemandMentions slot (st.internal.calls ++ remaining.map Demand.call) then
      closeFormal policy slot ticket body st
    else if here.isEmpty && checkTy body.ty then
      return (unclippedArrow slot body,({st with active := rest, localDemands := remaining} : State n).discharge ticket)
    else none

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
        closeSeed policy slot key out k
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


open Yulang.I144.C690.Fragment (Program)

def seedDraft : Program s n → Option (Draft n)
  | .ground i =>
    (Lexical.normalizedDraft (.ground i)).orElse (fun _ => draftWith closeWithValue (Lexical.normalizeInput i))
  | .family i => Lexical.normalizedDraft (.family (s := s) i)

def seedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← seedDraft i
  checked d.allowed d.code

end Yulang.I146.C699.Local.Seed
