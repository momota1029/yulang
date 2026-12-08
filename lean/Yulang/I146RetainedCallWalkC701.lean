import Yulang.I146SelfClosureRepresentableC700
import Yulang.I146HigherLocalLedgerC699

/-! The lexical constructor traversal is parameterized by one code-call
step. The frozen local ledger is retained as a comparison, with the same
closure state and equation shape. A negative result here means this
internal readback is not defined, never an external rejection. -/
namespace Yulang.I146.C701.Walk

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call Build)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local.Higher
open Yulang.I146.C699.Local (localArrow)
open Yulang.I146.C700.SelfDemand (Form classify authoredForms sealedRoot)
open Yulang.I146.C699.Local.ScalarLambda (binder)

abbrev CallPolicy (n : Nat) := Code n → Code n → State n → Option (Code n × State n)

mutual
  def scan (ds : Declarations Empty) (policy : ClosePolicy n) (call : CallPolicy n) :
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
          let (x,i) ← scan ds policy call fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match materialize ds policy call fuel x i with
              | some (_,changed) => if onlyLocalProgress i changed then changed else i
              | none => i
          scan ds policy call fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← scan ds policy call fuel env a st
        let (arg,j) ← scan ds policy call fuel env b i
        match fn with
        | .closure key body cap => do
          let (value,done) ← scan ds policy call fuel (arg::cap) body j
          return (value,done.discharge key)
        | .code typed =>
          let (argument,k) ← materialize ds policy call fuel arg j
          let (result,l) ← call typed argument k
          return (.code result,l)
      | .pair a b => do
        let (vx,i) ← scan ds policy call fuel env a st
        let (x,j) ← materialize ds policy call fuel vx i
        let (vy,k) ← scan ds policy call fuel env b j
        let (y,l) ← materialize ds policy call fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← scan ds policy call fuel env a st
        let (x,j) ← materialize ds policy call fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← scan ds policy call fuel env a st
        let (x,j) ← materialize ds policy call fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .variant tag a => do
        let (v,i) ← scan ds policy call fuel env a st
        let (x,j) ← materialize ds policy call fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← scan ds policy call fuel env a st
        let (x,j) ← materialize ds policy call fuel v i
        let d ← ds[op]?
        return (.code (← Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def materialize (ds : Declarations Empty) (policy : ClosePolicy n) (call : CallPolicy n) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let ((slot,arg),i) := newFormal st
        let (v,j) ← scan ds policy call fuel (.code arg :: env) b i
        let (out,k) ← materialize ds policy call fuel v j
        closeFormal policy slot key out k
  termination_by structural fuel _ _ => fuel
end

def walk (policy : ClosePolicy n) (call : CallPolicy n) (input : Input s) : Option (Code n × Build n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← scan input.declarations policy call budget (.code (.var (.param .argument)) :: captured)
      body ⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩
    let (code,done) ← materialize input.declarations policy call budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      some (code,done.internal)
    else none
  | _ => none

def retainedCall (f x : Code n) (st : State n) : Option (Code n × State n) :=
  match f.ty with
  | .var (.param .argument) => do
    let _ ← classify x
    let (out,next) := allocate st
    return (⟨out.ty,joined f.row out.row⟩,{next with internal :=
      {next.internal with calls := next.internal.calls ++ [⟨x,st.internal.next⟩]}})
  | _ => addCall f x st

def retainedFinish (out : Code n) (st : Build n) : Option (Draft n) := do
  let forms ← authoredForms st.calls
  if forms.contains .bare then some ⟨[],sealedRoot st.calls out⟩
  else Yulang.I146.C698.Shared.Assembly.Higher.finish out st

def retainedDraft (input : Input s) : Option (Draft n) := do
  let (out,st) ← walk localArrow retainedCall input
  retainedFinish out st

def retainedDisplay (i : Input s) : Option (Readback (Port n)) := do
  let d ← retainedDraft i
  checked d.allowed d.code

end Yulang.I146.C701.Walk
