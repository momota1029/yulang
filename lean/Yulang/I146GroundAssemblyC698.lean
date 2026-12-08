import Yulang.I146StructuralPortInvariantsC698
import Yulang.I145EchoStripCodeC697

/-! Constructor-driven ground candidate feeding the same checker. Zero
local declarations and single-variable equal input/output declarations
are structural signature cases, not recognizable program fixtures. -/
namespace Yulang.I146.C698.Shared.Assembly.Ground

open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input External)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR fromRowTerm render)
open Yulang.I145.C697.Emitter (eqTy eqRow)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I144.C690.Fragment (Program)

abbrev Code n := CompTerm (Name (Port n))
abbrev R n := RowTerm (Name (Port n))

def rows (xs : List Nat) : R n :=
  xs.foldr (fun op r => .join (.var (.operation op)) r) .empty

def external (x : External) : Code n := ⟨x.value.rename Empty.elim,rows x.immediate⟩

def joined (r s : R n) : R n :=
  if eqRow r s then r else
  match r,s with
  | .empty,_ => s
  | _,.empty => r
  | _,_ => .join r s

def merged (v w : Value n) : Value n := if eqTy v w then v else .union v w

def data (f : Value n → Value n → Value n) (l r : Code n) : Code n :=
  ⟨f l.ty r.ty,joined l.row r.row⟩

def liftType {d : Declaration Empty} (empty : d.locals = 0) (t : TyTerm (Empty ⊕ Fin d.locals)) : Value n :=
  t.rename (Sum.elim Empty.elim (fun i => Fin.elim0 (empty ▸ i)))

def relay (d : Declaration Empty) : Bool :=
  d.locals == 1 && (match d.input,d.output with
    | .var (.inr a),.var (.inr b) => a == b
    | _,_ => false)

def requestCode (d : Declaration Empty) (sent : Code n) : Option (Code n) :=
  let immediate := joined sent.row (rows (d.key :: d.extra))
  if zero : d.locals = 0 then
    if eqTy sent.ty (liftType zero d.input) then some ⟨liftType zero d.output,immediate⟩ else none
  else if relay d then some ⟨sent.ty,immediate⟩ else none

def handlerPorts (d : Declaration Empty) (action : Code n) (site : Nat) :
    Option (Code n × Code n) := do
  let (received,sent) ←
    if zero : d.locals = 0 then some (liftType zero d.input,liftType zero d.output)
    else if relay d then
      let t := TyTerm.var (.param (.site site))
      some (t,t)
    else none
  return (.pure received,.pure (.arrow sent .empty action.ty action.row))

def compile (ds : Declarations Empty) : List (Code n) → Resolved s → Nat → Option (Code n × Nat)
  | env,.var i,k => do return ((← env[i]?),k)
  | _,.lit b,k => some (.pure (.base b),k)
  | _,.emptyRecord,k => some (.pure .exactEmpty,k)
  | env,.pair a b,k => do
    let (x,j) ← compile ds env a k
    let (y,l) ← compile ds env b j
    return (data .pair x y,l)
  | env,.fst a,k => do
    let (x,j) ← compile ds env a k
    match x.ty with
    | .pair term _ => return (⟨term,x.row⟩,j)
    | _ => none
  | env,.snd a,k => do
    let (x,j) ← compile ds env a k
    match x.ty with
    | .pair _ term => return (⟨term,x.row⟩,j)
    | _ => none
  | env,.record label a b,k => do
    let (x,j) ← compile ds env a k
    let (y,l) ← compile ds env b j
    if literalRecord y.ty then return (data (.record label) x y,l) else none
  | env,.field label a,k => do
    let (x,j) ← compile ds env a k
    let term ← findField label x.ty
    return (⟨term,x.row⟩,j)
  | env,.variant label a,k => do
    let (x,j) ← compile ds env a k
    return (⟨.variant label x.ty,x.row⟩,j)
  | env,.branch a b c,k => do
    let (x,j) ← compile ds env a k
    if eqTy x.ty (.base .bool) then
      let (left,l) ← compile ds env b j
      let (right,m) ← compile ds env c l
      return (⟨merged left.ty right.ty,joined x.row (joined left.row right.row)⟩,m)
    else none
  | env,.app a b,k => do
    let (fn,j) ← compile ds env a k
    let (argument,l) ← compile ds env b j
    match fn.ty with
    | .arrow domain er result eff =>
      if eqTy domain argument.ty && eqRow er argument.row then return (⟨result,joined fn.row eff⟩,l)
      else none
    | _ => none
  | env,.letE a b,k => do
    if a.embed.isValue then none else
      let (x,j) ← compile ds env a k
      let (y,l) ← compile ds (.pure x.ty :: env) b j
      return (⟨y.ty,joined x.row y.row⟩,l)
  | env,.request op a,k => do
    let (arg,j) ← compile ds env a k
    let d ← ds[op]?
    return ((← requestCode d arg),j)
  | env,.handler permission op a b c,k => do
    let d ← ds[op]?
    if permission.allows d.key then
      let (x,j) ← compile ds env a k
      let (ret,l) ← compile ds (.pure x.ty :: env) b j
      let (arg,cont) ← handlerPorts d x l
      let (arm,m) ← compile ds (arg::cont::env) c (l+1)
      if (codeSlots arm).contains (.param (.site l)) then none else
        let after ← render (.minus [d.key] (fromRowTerm x.row))
        return (⟨merged ret.ty arm.ty,joined after (joined ret.row arm.row)⟩,m)
    else none
  | _,.lam _,_ | _,.boundary _ _,_ => none
termination_by structural _env t _next => t

def draft (i : Input s) : Option (Draft n) := do
  let (out,_) ← compile i.declarations (i.context.map external) i.body 0
  if (codeSlots out).any (fun x => match x with | .param _ => true | _ => false)
  then none else some ⟨[],out⟩

end Yulang.I146.C698.Shared.Assembly.Ground

namespace Yulang.I146.C698.Shared.Assembly
open Yulang.I144.C690.Fragment (Program)

def programDraft : Program s n → Option (Draft n)
  | .ground i => Ground.draft i
  | .family i => selectedDraft i.table i.ast

/-- One structural result checker for both input forms. This remains an
internal preparation, not the exterior infer/resume result or a decision
about unsupported inputs. -/
def programDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← programDraft i
  checked d.allowed d.code

end Yulang.I146.C698.Shared.Assembly
