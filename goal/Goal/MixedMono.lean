import Goal.SharedMonoCoverage
import Goal.ClosedValues

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical SharedMono

/-- Source de Bruijn positions and demand positions differ once a computed
let is inside a lambda. A mono frame reads its original symbolic producer. -/
inductive Frame (n : Nat) where
  | input (demand : Nat)
  | mono (producer : Ty (Fin n) .producer)
  | encoded (scheme : Signature)

def Frame.shift {n : Nat} : Frame n → Frame n
  | .input k => .input (k+1)
  | .mono t => .mono t
  | .encoded sig => .encoded sig

def pushInput {n : Nat} (frames : List (Frame n)) : List (Frame n) :=
  .input 0::frames.map Frame.shift

def demandRoot {n : Nat} (frames : List (Frame n)) (e : Expr) : Option (Nat × Nat) :=
  match FieldDemand.root e with
  | .var i =>
    match frames[i]? with
    | some (.input j) => some (i,j)
    | _ => none
  | _ => none

theorem demandRoot_shape {n : Nat} {frames : List (Frame n)} {e : Expr} {i j : Nat}
    (found : demandRoot frames e = some (i,j)) :
    FieldDemand.root e = .var i ∧ frames[i]? = some (.input j) := by
  unfold demandRoot at found
  cases root : FieldDemand.root e <;> try (simp [root] at found; done)
  rename_i k
  cases picked : frames[k]? with
  | none => simp [root,picked] at found
  | some frame =>
    cases frame with
    | input h =>
      simp [root,picked] at found
      obtain ⟨rfl,rfl⟩ := found
      exact ⟨rfl,picked⟩
    | mono t => simp [root,picked] at found
    | encoded sig => simp [root,picked] at found

def Frame.isInput {n : Nat} : Frame n → Bool
  | .input _ => true
  | .mono _ | .encoded _ => false

/-- Whether a demand at the result can reach an original lambda binder
without a producer judgement. A let may hide such a path even though the
old direct field-root operation cannot see it. -/
def tailInput (flags : List Bool) : Expr → Bool
  | .var i => flags[i]?.getD false
  | .field source _ => tailInput flags source
  | .letE _ body => tailInput (false::flags) body
  | _ => false
termination_by structural e => e

/- Signature read windows must accommodate both ambient declarations and
the closed introductions discovered in this expression. -/
mutual
  def valueBudget : Expr → Nat
    | .lam e | .field e _ => valueBudget e
    | .app f a => max (valueBudget f) (valueBudget a)
    | .letE rhs body =>
      max (if ClosedValues.closedIntro 0 rhs then Intro.binderCount rhs else 0)
        (max (valueBudget rhs) (valueBudget body))
    | .record rows => rowBudget rows
    | _ => 0
  termination_by structural e => e

  def rowBudget : List (Nat × Expr) → Nat
    | [] => 0
    | (_,head)::rest => max (valueBudget head) (rowBudget rest)
  termination_by structural rows => rows
end

mutual
  def width (bank : Nat) : Expr → Nat
    | .var _ => max 1 bank
    | .lam body => width bank body
    | .app fn arg => 2 + width bank fn + width bank arg
    | .letE rhs body => width bank rhs + width bank body
    | .record fields => widths bank fields
    | .field recv _ => 1+width bank recv
    | _ => 0
  termination_by structural e => e

  def widths (bank : Nat) : List (Nat × Expr) → Nat
    | [] => 0
    | (_,head)::tail => width bank head+widths bank tail
  termination_by structural xs => xs
end

def joinLet {n : Nat} (lhs rhs : Packet n) : Packet n :=
  ⟨rhs.body,lhs.bounds++rhs.bounds,lhs.needs++rhs.needs⟩

mutual
  def emit {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n)) (start : Nat) : Expr → Option (Packet n)
    | .lit value => some ⟨Intro.literalBody value,[],[]⟩
    | .var i =>
      match frames[i]? with
      | some (.mono t) => some ⟨t,[],[]⟩
      | some (.encoded sig) =>
        if room : start+sig.parameters≤n ∧ sig.parameters≤bank then
          some ⟨renamedSignature sig start room.1,[],[]⟩
        else none
      | some (.input demand) =>
        if room : start<n then
          let key : Fin n := ⟨start,room⟩
          some ⟨.param key,[],[(demand,.param key)]⟩
        else none
      | none =>
        match env.locals[i-frames.length]? with
        | none => none
        | some sig =>
          if room : start+sig.parameters≤n then some ⟨renamedSignature sig start room,[],[]⟩ else none
    | .lam body => (emit env bank (pushInput frames) start body).map
        (fun pack => ⟨.arrow (meet (here pack.needs)) pack.body,pack.bounds,outer pack.needs⟩)
    | .app fn arg =>
      if room : start+1<n then
        let input : Fin n := ⟨start,by omega⟩
        let output : Fin n := ⟨start+1,room⟩
        match emit env bank frames (start+2) fn with
        | none => none
        | some f =>
          match demandRoot frames arg with
          | some (_,j) => some (call f input output [] [(j,FieldDemand.pull arg (.param input))])
          | none =>
            if tailInput (frames.map Frame.isInput) arg then none else
              (emit env bank frames (start+2+width bank fn) arg).map
                (fun a => call f input output (.accepts a.body (.param input)::a.bounds) a.needs)
      else none
    | .letE rhs body =>
      if rhs.isValue then
        match ClosedValues.encode env rhs with
        | none => none
        | some sig =>
          if sig.parameters≤bank then emit env bank (.encoded sig::frames) start body else none
      else
        match emit env bank frames start rhs with
        | none => none
        | some right =>
          (emit env bank (.mono right.body::frames) (start+width bank rhs) body).map
            (joinLet right)
    | .record fields => (emitRows env bank frames start fields).map RowPacket.asValue
    | .field recv label =>
      if room : start<n then
        (emit env bank frames (start+1) recv).map (projection label ⟨start,room⟩)
      else none
    | _ => none
  termination_by structural e => e

  def emitRows {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
      (start : Nat) : List (Nat × Expr) → Option (RowPacket n)
    | [] => some (rowNil n)
    | (label,e)::tail =>
      match emit env bank frames start e with
      | none => none
      | some piece =>
        (emitRows env bank frames (start+width bank e) tail).map (rowCons label piece)
  termination_by structural xs => xs
end

/-- The frame list has one element per source binder, whereas the demand
list has one element per enclosing lambda. Neither list is reconstructed
from the other's length. -/
inductive Scope {n : Nat} (env : Env) (a : Assignment n) (demands : List Demand) :
    List (Frame n) → List Binding → Prop where
  | base : Scope env a demands [] (env.locals.map Binding.signature)
  | argument {d form rest ctx} : demands[form]? = some d →
      Scope env a demands rest ctx → Scope env a demands (.input form::rest) (.parameter d::ctx)
  | computed {code rest ctx} :
      Scope env a demands rest ctx → Scope env a demands (.mono code::rest) (.mono (code.subst a)::ctx)
  | encoded {rhs sig rest ctx} : ClosedValues.encode env rhs = some sig →
      Scope env a demands rest ctx → Scope env a demands (.encoded sig::rest) (.poly rhs ctx::ctx)

theorem Scope.shifted {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (input : Demand) : Scope env a (input::demands) (frames.map Frame.shift) ctx := by
  induction r with
  | base => exact .base
  | argument found scope ih => exact .argument found ih
  | computed scope ih => exact .computed ih
  | encoded proof scope ih => exact .encoded proof ih

theorem Scope.lambda {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (input : Demand) : Scope env a (input::demands) (pushInput frames) (.parameter input::ctx) :=
  .argument rfl (r.shifted input)

theorem Scope.input_read {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (i j : Nat) (input : Demand) (atFrame : frames[i]? = some (.input j))
    (atInput : demands[j]? = some input) : ctx[i]? = some (.parameter input) := by
  induction r generalizing i with
  | base => simp at atFrame
  | argument found r ih =>
    cases i with
    | zero =>
      simp at atFrame
      subst j
      have eq := Option.some.inj (found.symm.trans atInput)
      subst input
      rfl
    | succ i => exact ih i atFrame
  | computed r ih | encoded _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame

theorem Scope.mono_read {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (i : Nat) (u : Ty (Fin n) .producer) (atFrame : frames[i]? = some (.mono u)) :
    ctx[i]? = some (.mono (u.subst a)) := by
  induction r generalizing i with
  | base => simp at atFrame
  | argument found r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame
  | computed r ih =>
    cases i with
    | zero =>
      simp at atFrame
      subst u
      rfl
    | succ i => exact ih i atFrame
  | encoded _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame

theorem Scope.encoded_read {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (i : Nat) (sig : Signature) (atFrame : frames[i]? = some (.encoded sig)) :
    ∃ rhs captured, ctx[i]? = some (.poly rhs captured) ∧
      ClosedValues.encode env rhs = some sig := by
  induction r generalizing i with
  | base => simp at atFrame
  | argument found r ih | computed r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame
  | encoded good r ih =>
    cases i with
    | zero =>
      simp at atFrame
      subst sig
      exact ⟨_,_,rfl,good⟩
    | succ i => exact ih i atFrame

theorem Scope.ambient_read {n : Nat} {env : Env} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : Scope env a demands frames ctx)
    (i : Nat) (atFrame : frames[i]? = none) :
    ctx[i]? = env.locals[i-frames.length]?.map Binding.signature := by
  induction r generalizing i with
  | base => simp
  | argument found r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => simpa using ih i atFrame
  | computed r ih | encoded _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => simpa using ih i atFrame

end Yulang.Goal.MixedMono
