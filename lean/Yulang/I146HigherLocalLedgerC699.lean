import Yulang.I146LocalDemandModelsC699
import Yulang.I146ClosureLedgerComparisonsC698

/-! Preserve actual unfulfilled closure obligations, including an
authored lambda which is saved and never checked by a use. -/
namespace Yulang.I146.C699.Local.Higher

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value Draft Call Build)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local
open Yulang.I145.C696.Readback (codeSlots)

inductive Val (n s : Nat) where
  | code (value : Code n)
  | closure (ticket : Nat) (body : Resolved s) (captured : List (Val n s))

structure State (n : Nat) where
  internal : Build n
  serial : Nat := 0
  pending : List Nat := []
  active : List Nat := []
  localDemands : List (Demand n) := []

def State.discharge (st : State n) (key : Nat) : State n :=
  {st with pending := st.pending.filter (· != key)}

def allocate (st : State n) : Code n × State n :=
  let (c,i) := Yulang.I146.C698.Shared.Assembly.Higher.reserve st.internal
  (c,{st with internal := i})

def addCall (f x : Code n) (st : State n) : Option (Code n × State n) :=
  match f.ty with
  | .var (.param (.site j)) =>
    if st.active.contains j && !(codeSlots x).contains (.param (.site j)) then
      let (result,next) := allocate st
      let request : Demand n := ⟨.formal j,⟨x,st.internal.next⟩⟩
      some (⟨result.ty,joined f.row result.row⟩,{next with localDemands := next.localDemands ++ [request]})
    else none
  | _ => (Yulang.I146.C698.Shared.Assembly.Higher.emitCall f x st.internal).map
    (fun (c,j) => (c,{st with internal := j}))

def newFormal (st : State n) : (Nat × Code n) × State n :=
  let (code,next) := allocate st
  ((st.internal.next,code),{next with active := st.internal.next :: st.active})

abbrev ClosePolicy (n : Nat) := Nat → List (Call n) → Code n → Option (Code n)

def closeFormal (policy : ClosePolicy n) (slot ticket : Nat) (body : Code n) (st : State n) : Option (Code n × State n) := do
  let current :: outer := st.active | none
  if current != slot then none else
    let ownedHere := owned slot st.localDemands
    let remainder := withheld slot st.localDemands
    if noDemandMentions slot (st.internal.calls ++ remainder.map Demand.call) then
      let code ← policy slot ownedHere body
      return (code,({st with active := outer, localDemands := remainder} : State n).discharge ticket)
    else none

/-- Observational check for the non-local obligation suffix. A tentative
validation can allocate new numeric names, but is discarded wholesale
unless it leaves both outward call ledgers alone. -/
def onlyLocalProgress (start done : State n) : Bool :=
  done.internal.calls.length == start.internal.calls.length &&
  done.localDemands.length == start.localDemands.length &&
  done.active == start.active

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
          let (value,done) ← evaluate ds policy fuel (arg::cap) body j
          return (value,done.discharge key)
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
        return (.code (← Ground.requestCode d x),j)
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
    let captured := input.context.map (Val.code ∘ Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← evaluate input.declarations policy budget (.code (.var (.param .argument)) :: captured)
      body ⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩
    let (code,done) ← reify input.declarations policy budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      Yulang.I146.C698.Shared.Assembly.Higher.finish code done.internal
    else none
  | _ => none

def draft (input : Input s) : Option (Draft n) := draftWith localArrow input

end Yulang.I146.C699.Local.Higher

namespace Yulang.I146.C699.Local

open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port selectedDraft)

def continuationDraft : Program s n → Option (Draft n)
  | .family i => selectedDraft i.table i.ast
  | .ground i => (Yulang.I146.C698.Shared.Assembly.Ground.draft i).orElse (fun _ => Higher.draft i)

def continuationDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let draft ← continuationDraft i
  checked draft.allowed draft.code

end Yulang.I146.C699.Local
