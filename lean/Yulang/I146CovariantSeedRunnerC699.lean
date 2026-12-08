import Yulang.I146CovariantSeedTransportC699

/-! A closing strategy shared by a single constructor traversal.
A narrowed formal may reach an outward call only as the whole
bidirectional computation slot (both value and immediate row), or
not at all. Compound and self-dependent arguments stay deferred. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local (closeWithValue owned withheld noDemandMentions Demand localKey correlatedArrow)
open Yulang.I146.C699.Local.Higher (Val State addCall newFormal onlyLocalProgress)
open Yulang.I145.C697.Surface (checkTy)
open Yulang.I145.C697.Emitter (eqTy eqRow)
open Yulang.I145.C696.Readback (codeSlots)
open Monomorphic.Run (mayInline)

abbrev Closer (n : Nat) := Nat → Nat → Code n → State n → Option (Code n × State n)

def directOrAbsent (slot : Nat) (c : Call n) : Bool :=
  let name := localKey (n := n) slot
  (c.site != slot) &&
    (!(codeSlots c.input).contains name ||
      (eqTy c.input.ty (.var name) && eqRow c.input.row (.var name)))

def closeCovariant (slot ticket : Nat) (body : Code n) (st : State n) : Option (Code n × State n) :=
  (closeSeed closeWithValue slot ticket body st).orElse (fun _ => do
    let head :: rest := st.active | none
    if head != slot then none else
      let here := owned slot st.localDemands
      let remaining := withheld slot st.localDemands
      let others := st.internal.calls ++ remaining.map Demand.call
      if others.all (directOrAbsent slot) && noDemandMentions slot here && checkTy body.ty then
        return (correlatedArrow slot here body,({st with active := rest, localDemands := remaining} : State n).discharge ticket)
      else none)

mutual
  def evaluate (ds : Declarations Empty) (mode : Closer n) :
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
          let (x,i) ← evaluate ds mode fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match reify ds mode fuel x i with
              | some (_,changed) => if onlyLocalProgress i changed then changed else i
              | none => i
          evaluate ds mode fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← evaluate ds mode fuel env a st
        let (arg,j) ← evaluate ds mode fuel env b i
        match fn with
        | .closure key body cap => do
          if mayInline body arg then
            let (value,done) ← evaluate ds mode fuel (arg::cap) body j
            return (value,done.discharge key)
          else none
        | .code typed =>
          let (argument,k) ← reify ds mode fuel arg j
          let (result,l) ← addCall typed argument k
          return (.code result,l)
      | .pair a b => do
        let (vx,i) ← evaluate ds mode fuel env a st
        let (x,j) ← reify ds mode fuel vx i
        let (vy,k) ← evaluate ds mode fuel env b j
        let (y,l) ← reify ds mode fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← evaluate ds mode fuel env a st
        let (x,j) ← reify ds mode fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← evaluate ds mode fuel env a st
        let (x,j) ← reify ds mode fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .variant tag a => do
        let (v,i) ← evaluate ds mode fuel env a st
        let (x,j) ← reify ds mode fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← evaluate ds mode fuel env a st
        let (x,j) ← reify ds mode fuel v i
        let d ← ds[op]?
        return (.code (← Yulang.I146.C698.Shared.Assembly.Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def reify (ds : Declarations Empty) (mode : Closer n) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let ((slot,arg),i) := newFormal st
        let (v,j) ← evaluate ds mode fuel (.code arg :: env) b i
        let (out,k) ← reify ds mode fuel v j
        mode slot key out k
  termination_by structural fuel _ _ => fuel
end

def draftWith (mode : Closer n) (input : Input s) : Option (Draft n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Yulang.I146.C698.Shared.Assembly.Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← evaluate input.declarations mode budget (.code (.var (.param .argument)) :: captured)
      body ⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩
    let (code,done) ← reify input.declarations mode budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      Yulang.I146.C698.Shared.Assembly.Higher.finish code done.internal
    else none
  | _ => none


open Yulang.I144.C690.Fragment (Program)

def covariantDraft : Program s n → Option (Draft n)
  | .ground i => (seedDraft (.ground i)).orElse (fun _ => draftWith closeCovariant (Lexical.normalizeInput i))
  | .family i => seedDraft (.family (s := s) i)

def covariantDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← covariantDraft i
  checked d.allowed d.code

end Yulang.I146.C699.Local.Seed.Covariant
