import Yulang.I146BooleanReadbackC700

/-! One constructor-directed scalar walk carries a root Boolean ledger
through computations and numbered lexical handler scopes. Compiling a
subexpression may introduce an obligation instead of insisting it is
already discharged. No Boolean effect-row assumption is introduced. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (CompTerm TyTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port findField literalRecord)
open Yulang.I146.C698.Shared.Assembly.Ground (Code compile joined merged data requestCode handlerPorts)
open Yulang.I146.C698.Shared.IR (fromRowTerm render)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Emitter (eqTy eqRow)

def Plan.withCode (p : Plan n) (c : Code n) : Plan n := ⟨c,p.bool⟩
def Plan.both (p q : Plan n) (c : Code n) : Plan n := ⟨c,p.bool || q.bool⟩

def walk (table : Declarations Empty) : List (Code n) → Resolved s → Nat → Option (Plan n × Nat)
  | env,.branch g a b,k => do
    let (c,i) ← walk table env g k
    let needed ← test c.code.ty
    let (x,j) ← walk table env a i
    let (y,l) ← walk table env b j
    return (⟨branchCode c.code x.code y.code,((c.bool || needed) || x.bool) || y.bool⟩,l)
  | env,.pair a b,k => do
    let (x,i) ← walk table env a k
    let (y,j) ← walk table env b i
    return (x.both y (data .pair x.code y.code),j)
  | env,.fst a,k => do
    let (x,i) ← walk table env a k
    match x.code.ty with
    | .pair l _ => return (x.withCode ⟨l,x.code.row⟩,i)
    | _ => none
  | env,.snd a,k => do
    let (x,i) ← walk table env a k
    match x.code.ty with
    | .pair _ r => return (x.withCode ⟨r,x.code.row⟩,i)
    | _ => none
  | env,.record tag a b,k => do
    let (x,i) ← walk table env a k
    let (y,j) ← walk table env b i
    if literalRecord y.code.ty then
      return (x.both y (data (.record tag) x.code y.code),j)
    else none
  | env,.field tag a,k => do
    let (x,i) ← walk table env a k
    let f ← findField tag x.code.ty
    return (x.withCode ⟨f,x.code.row⟩,i)
  | env,.variant tag a,k => do
    let (x,i) ← walk table env a k
    return (x.withCode ⟨.variant tag x.code.ty,x.code.row⟩,i)
  | env,.app a b,k => do
    let (fn,i) ← walk table env a k
    let (arg,j) ← walk table env b i
    match fn.code.ty with
    | .arrow domain demand result row =>
      if eqTy domain arg.code.ty && eqRow demand arg.code.row then
        return (fn.both arg ⟨result,joined fn.code.row row⟩,j)
      else none
    | _ => none
  | env,.letE rhs body,k => do
    if rhs.embed.isValue then none else
      let (x,i) ← walk table env rhs k
      let (y,j) ← walk table (.pure x.code.ty :: env) body i
      return (x.both y ⟨y.code.ty,joined x.code.row y.code.row⟩,j)
  | env,.request op arg,k => do
    let (x,i) ← walk table env arg k
    let d ← table[op]?
    let c ← requestCode d x.code
    return (x.withCode c,i)
  | env,.handler permission op a b c,k => do
    let d ← table[op]?
    if permission.allows d.key then
      let (x,i) ← walk table env a k
      let (ret,j) ← walk table (.pure x.code.ty :: env) b i
      let (arg,cont) ← handlerPorts d x.code j
      let (arm,l) ← walk table (arg::cont::env) c (j+1)
      if (codeSlots arm.code).contains (.param (.site j)) then none else
        let after ← render (.minus [d.key] (fromRowTerm x.code.row))
        return (⟨⟨merged ret.code.ty arm.code.ty,joined after (joined ret.code.row arm.code.row)⟩,
          (x.bool || ret.bool) || arm.bool⟩,l)
    else none
  | env,t,k => (compile table env t k).map (fun ⟨q,last⟩ => (⟨q,false⟩,last))
termination_by structural _env t _k => t

end Yulang.I146.C700.BoolLedger
