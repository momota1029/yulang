import Yulang.I146GroundAssemblyTestsC698
import Yulang.I145BatchPublicCodeC697

/-! Internal lexical closure elaboration for nonrecursive higher-order
uses. It produces the same Draft as the scalar and shared-tail parts.
No outcome from this partial pass is a source rejection. -/
namespace Yulang.I146.C698.Shared.Assembly.Higher

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value Draft Call Build)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Emitter (eqTy eqRow)
open Ground (Code joined data)

inductive Val (n s : Nat) where
  | code (value : Code n)
  | closure (body : Resolved s) (captured : List (Val n s))

def reserve (st : Build n) : Code n × Build n :=
  (.var (.param (.site st.next)),{st with next := st.next+1})

def declaredApply (f x : Code n) : Option (Code n) :=
  match f.ty with
  | .arrow dom er ret e =>
    if eqTy dom x.ty && eqRow er x.row then some ⟨ret,joined f.row e⟩ else none
  | _ => none

def emitCall (f x : Code n) (st : Build n) : Option (Code n × Build n) :=
  match f.ty with
  | .var (.param .argument) =>
    let (out,next) := reserve st
    if !(codeSlots x).contains (.param .argument) then
      some (⟨out.ty,joined f.row out.row⟩,{next with calls := next.calls ++ [⟨x,st.next⟩]})
    else none
  | _ => (declaredApply f x).map (·,st)

mutual
  def evaluate (ds : Declarations Empty) :
      Nat → List (Val n s) → Resolved s → Build n → Option (Val n s × Build n)
    | 0,_,_,_ => none
    | fuel+1,env,term,st =>
      match term with
      | .var i => do return ((← env[i]?),st)
      | .lit b => some (.code (.pure (.base b)),st)
      | .emptyRecord => some (.code (.pure .exactEmpty),st)
      | .lam b => some (.closure b env,st)
      | .letE a b => do
        if !Yulang.I144.C693.GenericFamily.pureValue a then none else
          let (x,i) ← evaluate ds fuel env a st
          evaluate ds fuel (x::env) b i
      | .app a b => do
        let (fn,i) ← evaluate ds fuel env a st
        let (arg,j) ← evaluate ds fuel env b i
        match fn with
        | .closure body cap => evaluate ds fuel (arg::cap) body j
        | .code typed =>
          let (argument,k) ← reify ds fuel arg j
          let (result,l) ← emitCall typed argument k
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
  def reify (ds : Declarations Empty) : Nat → Val n s → Build n → Option (Code n × Build n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure b env => do
        let (arg,i) := reserve st
        let (v,j) ← evaluate ds fuel (.code arg :: env) b i
        let (out,k) ← reify ds fuel v j
        return (.pure (.arrow arg.ty arg.row out.ty out.row),k)
  termination_by structural fuel _ _ => fuel
end

def allowedValue : Value n → Bool
  | .var (.param .argument) => false
  | .pair a b | .union a b | .inter a b | .record _ a b | .arrow a _ b _ =>
    allowedValue a && allowedValue b
  | .variant _ a => allowedValue a
  | .required _ _ | .recordDefault _ _ _ => false
  | _ => true

def demand (call : Call n) : Value n :=
  let result : Code n := .var (.param (.site call.site))
  .arrow call.input.ty call.input.row result.ty result.row

def finish (out : Code n) (st : Build n) : Option (Draft n) :=
  if allowedValue out.ty && !st.calls.isEmpty then
    let value := st.calls.foldr (fun call rest => .inter (demand call) rest) .top
    some ⟨[],.pure (.arrow value (.var (.param .argument)) out.ty out.row)⟩
  else none

def termSize : Resolved s → Nat
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a => 1+termSize a
  | .branch a b c | .handler _ _ a b c => 1+termSize a+termSize b+termSize c
  | .app a b | .pair a b | .letE a b | .record _ a b => 1+termSize a+termSize b
  | _ => 1

def draft (input : Input s) : Option (Draft n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Ground.external)
    let building := termSize body * 4 + 4
    let (v,st) ← evaluate input.declarations building (.code (.var (.param .argument)) :: captured)
      body Assembly.base
    let (code,finished) ← reify input.declarations building v st
    finish code finished
  | _ => none

end Yulang.I146.C698.Shared.Assembly.Higher

namespace Yulang.I146.C698.Shared.Assembly
open Yulang.I144.C690.Fragment (Program)

def finalDraft : Program s n → Option (Draft n)
  | .family i => selectedDraft i.table i.ast
  | .ground i => (Ground.draft i).orElse (fun _ => Higher.draft i)

def combinedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← finalDraft i
  checked d.allowed d.code

end Yulang.I146.C698.Shared.Assembly
