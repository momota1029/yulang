import Yulang.I146JointLexicalWalkC701

/-! §10.5 branch generation adds a value obligation to an already issued
outward result. No row constraint is added. The frozen traversal is
left unchanged; this internal trial is not a new exterior. -/
namespace Yulang.I146.C702.Guard

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Build Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined merged)
open Yulang.I146.C699.Local.Higher (Val newFormal onlyLocalProgress)
open Yulang.I146.C699.Local.Seed.Covariant (Closer)
open Yulang.I146.C699.Local.Monomorphic.Run (mayInline)
open Yulang.I146.C701.Walk (CallPolicy)
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C701.Signed (permittedValue)

structure State (n : Nat) where
  core : Yulang.I146.C699.Local.Higher.State n
  booleanSites : List Nat

def ownsSite (b : Build n) (i : Nat) : Bool :=
  i < b.next && b.calls.any (fun c => c.site == i)

def recordGuard (g : Code n) (st : State n) : Option (State n) :=
  if Yulang.I145.C697.Emitter.eqTy g.ty (.base .bool) then some st
  else
    match g.ty with
    | .var (.param (.site i)) =>
      if ownsSite st.core.internal i then some {st with booleanSites := st.booleanSites ++ [i]}
      else none
    | _ => none

def preserveSpeculation (before after : State n) : Bool :=
  onlyLocalProgress before.core after.core && before.booleanSites == after.booleanSites

mutual
  def scan (ds : Declarations Empty) (mode : Closer n) (step : CallPolicy n) :
      Nat → List (Val n s) → Resolved s → State n → Option (Val n s × State n)
    | 0,_,_,_ => none
    | fuel+1,env,term,st =>
      match term with
      | .var i => do return ((← env[i]?),st)
      | .lit b => some (.code (.pure (.base b)),st)
      | .emptyRecord => some (.code (.pure .exactEmpty),st)
      | .lam b => some (.closure st.core.serial b env,{st with core := {st.core with serial := st.core.serial+1, pending := st.core.serial :: st.core.pending}})
      | .letE a b => do
        if !Yulang.I144.C693.GenericFamily.pureValue a then none else
          let (x,i) ← scan ds mode step fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match materialize ds mode step fuel x i with
              | some (_,changed) => if preserveSpeculation i changed then changed else i
              | none => i
          scan ds mode step fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← scan ds mode step fuel env a st
        let (arg,j) ← scan ds mode step fuel env b i
        match fn with
        | .closure key body cap => do
          if mayInline body arg then
            let (value,done) ← scan ds mode step fuel (arg::cap) body j
            return (value,{done with core := done.core.discharge key})
          else none
        | .code typed =>
          let (argument,k) ← materialize ds mode step fuel arg j
          let (result,l) ← step typed argument k.core
          return (.code result,{k with core := l})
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
        let required ← recordGuard g j
        let (u,k) ← scan ds mode step fuel env lhs required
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
        let ((slot,arg),i) := newFormal st.core
        let (v,j) ← scan ds mode step fuel (.code arg :: env) b {st with core := i}
        let (out,k) ← materialize ds mode step fuel v j
        let (closed,done) ← mode slot key out k.core
        return (closed,{k with core := done})
  termination_by structural fuel _ _ => fuel
end

def traverse (mode : Closer n) (step : CallPolicy n) (input : Input s) : Option (Code n × State n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Yulang.I146.C698.Shared.Assembly.Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← scan input.declarations mode step budget (.code (.var (.param .argument)) :: captured)
      body ⟨⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩,[]⟩
    let (code,done) ← materialize input.declarations mode step budget v st
    if done.core.pending.isEmpty && done.core.localDemands.isEmpty && done.core.active.isEmpty then
      some (code,done)
    else none
  | _ => none


def substitution (ss : List Nat) (name : Name (Port n)) : Code n :=
  match name with
  | .param (.site i) =>
    if ss.contains i then ⟨.inter (.var name) (.base .bool),.var name⟩ else .var name
  | _ => .var name

def sealDraft (code : Code n) (st : State n) : Option (Draft n) :=
  let b := st.core.internal
  if !b.calls.isEmpty && b.calls.all (fun q => permittedValue true q.input.ty) &&
      st.booleanSites.all (ownsSite b) then
    some ⟨[],(sealedRoot b.calls code).subst (substitution st.booleanSites)⟩
  else none

def draft (input : Input s) : Option (Draft n) := do
  let (result,st) ← traverse closingTrial signedCall input
  sealDraft result st

def display (input : Input s) : Option (Readback (Port n)) := do
  let out ← draft input
  checked out.allowed out.code

end Yulang.I146.C702.Guard
