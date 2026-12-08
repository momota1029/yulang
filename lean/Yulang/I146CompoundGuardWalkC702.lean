import Yulang.I146CompoundGuardRulesC702

/-! Parameterize the constructor's condition action, so the atomic
and compound rules share one transition interface. This is still an
internal traversal, not a new exterior and not a shape recognizer. -/
namespace Yulang.I146.C702.Guard.Compound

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


abbrev Action (n : Nat) := Code n → State n → Option (State n)

mutual
  def scanWith (ds : Declarations Empty) (mode : Closer n) (step : CallPolicy n) (guardAction : Action n) :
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
          let (x,i) ← scanWith ds mode step guardAction fuel env a st
          -- An independently checkable value RHS can finish its closure
          -- obligation now, but an added demand is never discarded.
          let ready := match x with
            | .code _ => i
            | .closure _ _ _ =>
              match materializeWith ds mode step guardAction fuel x i with
              | some (_,changed) => if preserveSpeculation i changed then changed else i
              | none => i
          scanWith ds mode step guardAction fuel (x::env) b ready
      | .app a b => do
        let (fn,i) ← scanWith ds mode step guardAction fuel env a st
        let (arg,j) ← scanWith ds mode step guardAction fuel env b i
        match fn with
        | .closure key body cap => do
          if mayInline body arg then
            let (value,done) ← scanWith ds mode step guardAction fuel (arg::cap) body j
            return (value,{done with core := done.core.discharge key})
          else none
        | .code typed =>
          let (argument,k) ← materializeWith ds mode step guardAction fuel arg j
          let (result,l) ← step typed argument k.core
          return (.code result,{k with core := l})
      | .pair a b => do
        let (vx,i) ← scanWith ds mode step guardAction fuel env a st
        let (x,j) ← materializeWith ds mode step guardAction fuel vx i
        let (vy,k) ← scanWith ds mode step guardAction fuel env b j
        let (y,l) ← materializeWith ds mode step guardAction fuel vy k
        return (.code (data .pair x y),l)
      | .fst a => do
        let (v,i) ← scanWith ds mode step guardAction fuel env a st
        let (x,j) ← materializeWith ds mode step guardAction fuel v i
        match x.ty with
        | .pair first _ => return (.code ⟨first,x.row⟩,j)
        | _ => none
      | .snd a => do
        let (v,i) ← scanWith ds mode step guardAction fuel env a st
        let (x,j) ← materializeWith ds mode step guardAction fuel v i
        match x.ty with
        | .pair _ last => return (.code ⟨last,x.row⟩,j)
        | _ => none
      | .branch guard lhs rhs => do
        let (gv,i) ← scanWith ds mode step guardAction fuel env guard st
        let (g,j) ← materializeWith ds mode step guardAction fuel gv i
        let required ← guardAction g j
        let (u,k) ← scanWith ds mode step guardAction fuel env lhs required
        let (l,m) ← materializeWith ds mode step guardAction fuel u k
        let (v,n) ← scanWith ds mode step guardAction fuel env rhs m
        let (r,done) ← materializeWith ds mode step guardAction fuel v n
        return (.code ⟨merged l.ty r.ty,joined g.row (joined l.row r.row)⟩,done)
      | .variant tag a => do
        let (v,i) ← scanWith ds mode step guardAction fuel env a st
        let (x,j) ← materializeWith ds mode step guardAction fuel v i
        return (.code ⟨.variant tag x.ty,x.row⟩,j)
      | .request op a => do
        let (v,i) ← scanWith ds mode step guardAction fuel env a st
        let (x,j) ← materializeWith ds mode step guardAction fuel v i
        let d ← ds[op]?
        return (.code (← Yulang.I146.C698.Shared.Assembly.Ground.requestCode d x),j)
      | _ => none
  termination_by structural fuel _ _ _ => fuel
  def materializeWith (ds : Declarations Empty) (mode : Closer n) (step : CallPolicy n) (guardAction : Action n) : Nat → Val n s → State n → Option (Code n × State n)
    | 0,_,_ => none
    | fuel+1,val,st =>
      match val with
      | .code c => some (c,st)
      | .closure key b env => do
        let ((slot,arg),i) := newFormal st.core
        let (v,j) ← scanWith ds mode step guardAction fuel (.code arg :: env) b {st with core := i}
        let (out,k) ← materializeWith ds mode step guardAction fuel v j
        let (closed,done) ← mode slot key out k.core
        return (closed,{k with core := done})
  termination_by structural fuel _ _ => fuel
end

def traverseWith (mode : Closer n) (step : CallPolicy n) (guardAction : Action n) (input : Input s) : Option (Code n × State n) := do
  match input.body with
  | .lam body =>
    let captured := input.context.map (Val.code ∘ Yulang.I146.C698.Shared.Assembly.Ground.external)
    let budget := Yulang.I146.C698.Shared.Assembly.Higher.termSize body * 4 + 4
    let (v,st) ← scanWith input.declarations mode step guardAction budget (.code (.var (.param .argument)) :: captured)
      body ⟨⟨Yulang.I146.C698.Shared.Assembly.base,0,[],[],[]⟩,[]⟩
    let (code,done) ← materializeWith input.declarations mode step guardAction budget v st
    if done.core.pending.isEmpty && done.core.localDemands.isEmpty && done.core.active.isEmpty then
      some (code,done)
    else none
  | _ => none


def compoundDraft (input : Input s) : Option (Draft n) := do
  let (c,st) ← traverseWith closingTrial signedCall appendAll input
  sealDraft c st

def compoundDisplay (input : Input s) : Option (Readback (Port n)) := do
  let d ← compoundDraft input
  checked d.allowed d.code

theorem atomic_rule_reuses_the_same_walk (ds : Declarations Empty) (mode : Closer n)
    (call : CallPolicy n) (fuel : Nat) :
    (∀ (env : List (Val n s)) (term : Resolved s) (st : State n),
      scanWith ds mode call recordGuard fuel env term st = scan ds mode call fuel env term st) ∧
    (∀ (v : Val n s) (st : State n),
      materializeWith ds mode call recordGuard fuel v st = materialize ds mode call fuel v st) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    constructor
    · intro env term st
      cases term <;> simp only [scanWith,scan,ih.1,ih.2]
      case app f x =>
        cases a : scan ds mode call k env f st with
        | none => rfl
        | some got =>
          rcases got with ⟨fn,i⟩
          cases b : scan ds mode call k env x i with
          | none => rfl
          | some used =>
            rcases used with ⟨v,j⟩
            cases fn <;> rfl
      case letE a b =>
        cases returned : scan ds mode call k env a st with
        | none => rfl
        | some got =>
          rcases got with ⟨v,i⟩
          cases v <;> rfl
      case fst a =>
        cases first : scan ds mode call k env a st with
        | none => rfl
        | some got =>
          rcases got with ⟨v,i⟩
          cases read : materialize ds mode call k v i with
          | none => rfl
          | some result =>
            rcases result with ⟨c,j⟩
            cases c.ty <;> rfl
      case snd a =>
        cases first : scan ds mode call k env a st with
        | none => rfl
        | some got =>
          rcases got with ⟨v,i⟩
          cases read : materialize ds mode call k v i with
          | none => rfl
          | some result =>
            rcases result with ⟨c,j⟩
            cases c.ty <;> rfl
    · intro v st
      cases v <;> simp only [materializeWith,materialize,ih.1,ih.2]

end Yulang.I146.C702.Guard.Compound
