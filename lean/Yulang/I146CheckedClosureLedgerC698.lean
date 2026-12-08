import Yulang.I146AllRequiredDisplayC698

/-! Preserve actual unfulfilled closure obligations, including an
authored lambda which is saved and never checked by a use. -/
namespace Yulang.I146.C698.Shared.Assembly.HigherChecked

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value Draft Call Build)
open Ground (Code joined data)

inductive Val (n s : Nat) where
  | code (value : Code n)
  | closure (ticket : Nat) (body : Resolved s) (captured : List (Val n s))

structure State (n : Nat) where
  internal : Build n
  serial : Nat := 0
  pending : List Nat := []

def State.discharge (st : State n) (key : Nat) : State n :=
  {st with pending := st.pending.filter (· != key)}

def allocate (st : State n) : Code n × State n :=
  let (c,i) := Higher.reserve st.internal
  (c,{st with internal := i})

def addCall (f x : Code n) (st : State n) : Option (Code n × State n) :=
  (Higher.emitCall f x st.internal).map fun (c,j) => (c,{st with internal := j})

mutual
  def evaluate (ds : Declarations Empty) :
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
          let (x,i) ← evaluate ds fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match reify ds fuel x i with
              | some (_,changed) => if changed.internal.calls.length = i.internal.calls.length then changed else i
              | none => i
          evaluate ds fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← evaluate ds fuel env a st
        let (arg,j) ← evaluate ds fuel env b i
        match fn with
        | .closure key body cap => do
          let (value,done) ← evaluate ds fuel (arg::cap) body j
          return (value,done.discharge key)
        | .code typed =>
          let (argument,k) ← reify ds fuel arg j
          let (result,l) ← addCall typed argument k
          return (.code result,l)
      | .pair a b => do
        let (vx,i) ← evaluate ds fuel env a st
        let (x,j) ← reify ds fuel vx i
        let (vy,k) ← evaluate ds fuel env b j
        let (y,l) ← reify ds fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← evaluate ds fuel env a st
        let (x,j) ← reify ds fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← evaluate ds fuel env a st
        let (x,j) ← reify ds fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .variant tag a => do
        let (v,i) ← evaluate ds fuel env a st
        let (x,j) ← reify ds fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← evaluate ds fuel env a st
        let (x,j) ← reify ds fuel v i
        let d ← ds[op]?
        return (.code (← Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def reify (ds : Declarations Empty) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let (arg,i) := allocate st
        let (v,j) ← evaluate ds fuel (.code arg :: env) b i
        let (out,k) ← reify ds fuel v j
        return (.pure (.arrow arg.ty arg.row out.ty out.row),k.discharge key)
  termination_by structural fuel _ _ => fuel
end

def draft (input : Input s) : Option (Draft n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Ground.external)
    let budget := Higher.termSize body * 4 + 4
    let (v,st) ← evaluate input.declarations budget (.code (.var (.param .argument)) :: captured)
      body ⟨Assembly.base,0,[]⟩
    let (code,done) ← reify input.declarations budget v st
    if done.pending.isEmpty then Higher.finish code done.internal else none
  | _ => none

end Yulang.I146.C698.Shared.Assembly.HigherChecked

namespace Yulang.I146.C698.Shared.Assembly
open Yulang.I144.C690.Fragment (Program)

def auditedDraft : Program s n → Option (Draft n)
  | .family i => selectedDraft i.table i.ast
  | .ground i => (Ground.draft i).orElse (fun _ => HigherChecked.draft i)

def auditedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let draft ← auditedDraft i
  checked draft.allowed draft.code

end Yulang.I146.C698.Shared.Assembly
