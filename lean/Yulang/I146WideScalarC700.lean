import Yulang.I146StructuralSubtypeC700

/-! The scalar traversal differs only in how it validates a known
arrow application. Parameterizing that check avoids special cases
for union-bearing operation continuations. -/
namespace Yulang.I146.C700.Wide

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port findField literalRecord)
open Yulang.I146.C698.Shared.Assembly.Ground (Code compile joined merged data requestCode handlerPorts)
open Yulang.I146.C698.Shared.IR (fromRowTerm render)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I146.C700.BoolLedger (Plan test branchCode)

abbrev Gate n := Code n → Code n → Bool

def GateSound (consider : Gate n) : Prop :=
  ∀ a b, consider a b = true → ∀ ρ : Name (Port n) → Computation,
    Comp.le Common.model (a.eval Common.model ρ) (b.eval Common.model ρ)

def structuralGate (a b : Code n) : Bool :=
  Subtype.valueLE a.ty b.ty && Subtype.rowLE a.row b.row

theorem structural_gate_sound : GateSound (n := n) structuralGate := by
  intro a b passed ρ
  obtain ⟨t,r⟩ := Bool.and_eq_true_iff.mp passed
  exact ⟨Subtype.valueLE_sound _ _ ρ t,Subtype.rowLE_sound _ _ ρ r⟩

def walk (gate : Gate n) (table : Declarations Empty) : List (Code n) → Resolved s → Nat → Option (Plan n × Nat)
  | env,.branch g a b,k => do
    let (c,i) ← walk gate table env g k
    let needed ← test c.code.ty
    let (x,j) ← walk gate table env a i
    let (y,l) ← walk gate table env b j
    return (⟨branchCode c.code x.code y.code,((c.bool || needed) || x.bool) || y.bool⟩,l)
  | env,.pair a b,k => do
    let (x,i) ← walk gate table env a k
    let (y,j) ← walk gate table env b i
    return (x.both y (data .pair x.code y.code),j)
  | env,.fst a,k => do
    let (x,i) ← walk gate table env a k
    match x.code.ty with
    | .pair l _ => return (x.withCode ⟨l,x.code.row⟩,i)
    | _ => none
  | env,.snd a,k => do
    let (x,i) ← walk gate table env a k
    match x.code.ty with
    | .pair _ r => return (x.withCode ⟨r,x.code.row⟩,i)
    | _ => none
  | env,.record tag a b,k => do
    let (x,i) ← walk gate table env a k
    let (y,j) ← walk gate table env b i
    if literalRecord y.code.ty then
      return (x.both y (data (.record tag) x.code y.code),j)
    else none
  | env,.field tag a,k => do
    let (x,i) ← walk gate table env a k
    let f ← findField tag x.code.ty
    return (x.withCode ⟨f,x.code.row⟩,i)
  | env,.variant tag a,k => do
    let (x,i) ← walk gate table env a k
    return (x.withCode ⟨.variant tag x.code.ty,x.code.row⟩,i)
  | env,.app a b,k => do
    let (fn,i) ← walk gate table env a k
    let (arg,j) ← walk gate table env b i
    match fn.code.ty with
    | .arrow domain demand result row =>
      if gate arg.code ⟨domain,demand⟩ then
        return (fn.both arg ⟨result,joined fn.code.row row⟩,j)
      else none
    | _ => none
  | env,.letE rhs body,k => do
    if rhs.embed.isValue then none else
      let (x,i) ← walk gate table env rhs k
      let (y,j) ← walk gate table (.pure x.code.ty :: env) body i
      return (x.both y ⟨y.code.ty,joined x.code.row y.code.row⟩,j)
  | env,.request op arg,k => do
    let (x,i) ← walk gate table env arg k
    let d ← table[op]?
    let c ← requestCode d x.code
    return (x.withCode c,i)
  | env,.handler permission op a b c,k => do
    let d ← table[op]?
    if permission.allows d.key then
      let (x,i) ← walk gate table env a k
      let (ret,j) ← walk gate table (.pure x.code.ty :: env) b i
      let (arg,cont) ← handlerPorts d x.code j
      let (arm,l) ← walk gate table (arg::cont::env) c (j+1)
      if (codeSlots arm.code).contains (.param (.site j)) then none else
        let after ← render (.minus [d.key] (fromRowTerm x.code.row))
        return (⟨⟨merged ret.code.ty arm.code.ty,joined after (joined ret.code.row arm.code.row)⟩,
          (x.bool || ret.bool) || arm.bool⟩,l)
    else none
  | env,t,k => (compile table env t k).map (fun ⟨q,last⟩ => (⟨q,false⟩,last))
termination_by structural _env t _k => t

end Yulang.I146.C700.Wide
