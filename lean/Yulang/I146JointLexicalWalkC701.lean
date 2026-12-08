import Yulang.I146OutwardCaptureModelC701

/-! One guarded lexical traversal with both a closure and a call policy.
This is an internal experiment: the frozen named entrances are not edited.
It does not recognize a fixture or test a solved input. -/
namespace Yulang.I146.C701.Joint

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Build)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined merged)
open Yulang.I146.C699.Local.Higher (State Val newFormal onlyLocalProgress)
open Yulang.I146.C699.Local.Seed.Covariant (Closer)
open Yulang.I146.C699.Local.Monomorphic.Run (mayInline)
open Yulang.I146.C701.Walk (CallPolicy)
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C701.Signed (permittedValue)

mutual
  def scan (ds : Declarations Empty) (mode : Closer n) (step : CallPolicy n) :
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
          let (x,i) ← scan ds mode step fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match materialize ds mode step fuel x i with
              | some (_,changed) => if onlyLocalProgress i changed then changed else i
              | none => i
          scan ds mode step fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← scan ds mode step fuel env a st
        let (arg,j) ← scan ds mode step fuel env b i
        match fn with
        | .closure key body cap => do
          if mayInline body arg then
            let (value,done) ← scan ds mode step fuel (arg::cap) body j
            return (value,done.discharge key)
          else none
        | .code typed =>
          let (argument,k) ← materialize ds mode step fuel arg j
          let (result,l) ← step typed argument k
          return (.code result,l)
      | .pair a b => do
        let (vx,i) ← scan ds mode step fuel env a st
        let (x,j) ← materialize ds mode step fuel vx i
        let (vy,k) ← scan ds mode step fuel env b j
        let (y,l) ← materialize ds mode step fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← scan ds mode step fuel env a st
        let (x,j) ← materialize ds mode step fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← scan ds mode step fuel env a st
        let (x,j) ← materialize ds mode step fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .branch guard lhs rhs => do
        let (gv,i) ← scan ds mode step fuel env guard st
        let (g,j) ← materialize ds mode step fuel gv i
        if !Yulang.I145.C697.Emitter.eqTy g.ty (.base .bool) then none else
          let (u,k) ← scan ds mode step fuel env lhs j
          let (l,m) ← materialize ds mode step fuel u k
          let (v,n) ← scan ds mode step fuel env rhs m
          let (r,done) ← materialize ds mode step fuel v n
          return (.code ⟨merged l.ty r.ty,joined g.row (joined l.row r.row)⟩,done)
      | .variant tag a => do
        let (v,i) ← scan ds mode step fuel env a st
        let (x,j) ← materialize ds mode step fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← scan ds mode step fuel env a st
        let (x,j) ← materialize ds mode step fuel v i
        let d ← ds[op]?
        return (.code (← Yulang.I146.C698.Shared.Assembly.Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def materialize (ds : Declarations Empty) (mode : Closer n) (step : CallPolicy n) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let ((slot,arg),i) := newFormal st
        let (v,j) ← scan ds mode step fuel (.code arg :: env) b i
        let (out,k) ← materialize ds mode step fuel v j
        mode slot key out k
  termination_by structural fuel _ _ => fuel
end

def traverse (mode : Closer n) (step : CallPolicy n) (input : Input s) : Option (Code n × Build n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Yulang.I146.C698.Shared.Assembly.Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← scan input.declarations mode step budget (.code (.var (.param .argument)) :: captured)
      body ⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩
    let (code,done) ← materialize input.declarations mode step budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      some (code,done.internal)
    else none
  | _ => none


open Yulang.I144.C690.Fragment (Program)

def draft (input : Input s) : Option (Draft n) := do
  let (result,st) ← traverse closingTrial signedCall input
  if !st.calls.isEmpty && st.calls.all (fun q => permittedValue true q.input.ty) then
    some ⟨[],sealedRoot st.calls result⟩
  else none

def display (input : Input s) : Option (Readback (Port n)) := do
  let out ← draft input
  checked out.allowed out.code

end Yulang.I146.C701.Joint
