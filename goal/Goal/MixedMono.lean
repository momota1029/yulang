import Goal.SharedMonoCoverage
import Goal.ClosedValues
import Goal.CapturedConstant
import Goal.MonomorphicCtor
import Goal.DefaultCase
import Goal.ClosedCase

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
  | bounded (scheme : Scheme)
  | captured (lambdas demand : Nat)

def Frame.shift {n : Nat} : Frame n → Frame n
  | .input k => .input (k+1)
  | .mono t => .mono t
  | .encoded sig => .encoded sig
  | .bounded scheme => .bounded scheme
  | .captured k j => .captured k (j+1)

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
    | encoded sig | bounded _ => simp [root,picked] at found
    | captured k j => simp [root,picked] at found

def Frame.isInput {n : Nat} : Frame n → Bool
  | .input _ => true
  | .mono _ | .encoded _ | .bounded _ | .captured _ _ => false

/-- Whether a demand at the result can reach an original lambda binder
without a producer judgement. A let may hide such a path even though the
old direct field-root operation cannot see it. -/
def tailInput (flags : List Bool) : Expr → Bool
  | .var i => flags[i]?.getD false
  | .field source _ => tailInput flags source
  | .letE _ body => tailInput (false::flags) body
  | _ => false
termination_by structural e => e

structure Capture where
  lambdas : Nat
  physical : Nat
  demand : Nat

def captureProbe {n : Nat} (frames : List (Frame n)) (term : Expr) : Option Capture := do
  let (k,i) ← CapturedConstant.split term
  if 0<k ∧ k≤i then
    match frames[i-k]? with
    | some (.input j) => some ⟨k,i-k,j⟩
    | _ => none
  else none

theorem captureProbe_shape {n : Nat} (frames : List (Frame n)) (term : Expr) (cap : Capture)
    (found : captureProbe frames term = some cap) :
    0<cap.lambdas ∧ term = CapturedConstant.abstraction cap.lambdas (.var (cap.lambdas+cap.physical)) ∧
       frames[cap.physical]? = some (.input cap.demand) := by
  unfold captureProbe at found
  cases read : CapturedConstant.split term with
  | none => simp [read] at found
  | some result =>
    rcases result with ⟨k,i⟩
    by_cases guard : 0<k ∧ k≤i
    · cases selected : frames[i-k]? with
      | none => simp [read,guard,selected] at found
      | some frame =>
        cases frame with
        | input j =>
          simp [read,guard,selected] at found
          subst cap
          refine ⟨guard.1,?_,selected⟩
          exact (CapturedConstant.split_exact term k i read).trans (by
            congr 2
            change i = k+(i-k)
            omega)
        | mono _ | encoded _ | bounded _ | captured _ _ => simp [read,guard,selected] at found
    · simp [read,guard] at found

def valueFrame {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n)) (rhs : Expr) : Option (Frame n) :=
  match ClosedValues.encode env rhs with
  | some sig => if sig.parameters≤bank then some (.encoded sig) else none
  | none => (captureProbe frames rhs).map (fun cap => .captured cap.lambdas cap.demand)

theorem valueFrame_shape {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
    (rhs : Expr) (out : Frame n) (returned : valueFrame env bank frames rhs = some out) :
    (∃ sig, ClosedValues.encode env rhs = some sig ∧ .encoded sig = out) ∨
    ∃ cap, captureProbe frames rhs = some cap ∧ .captured cap.lambdas cap.demand = out := by
  unfold valueFrame at returned
  cases encoded : ClosedValues.encode env rhs with
  | some sig =>
    by_cases fit : sig.parameters≤bank
    · simp [encoded,fit] at returned
      exact .inl ⟨sig,rfl,returned⟩
    · simp [encoded,fit] at returned
  | none =>
    cases captured : captureProbe frames rhs with
    | none => simp [encoded,captured] at returned
    | some cap =>
      simp [encoded,captured] at returned
      exact .inr ⟨cap,rfl,returned⟩

theorem valueFrame_noInput {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
    (rhs : Expr) (out : Frame n) (returned : valueFrame env bank frames rhs = some out) :
    Frame.isInput out = false := by
  rcases valueFrame_shape env bank frames rhs out returned with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem valueFrame_noMono {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
    (rhs : Expr) (out : Frame n) (returned : valueFrame env bank frames rhs = some out)
    (t : Ty (Fin n) .producer) : Frame.mono t ≠ out := by
  rcases valueFrame_shape env bank frames rhs out returned with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> intro h <;> cases h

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
    | .caseE lhs arms => max (valueBudget lhs) (armBudget arms)
    | _ => 0
  termination_by structural e => e

  def rowBudget : List (Nat × Expr) → Nat
    | [] => 0
    | (_,head)::rest => max (valueBudget head) (rowBudget rest)
  termination_by structural rows => rows
  def armBudget : List (Pattern × Expr) → Nat
    | [] => 0
    | (_,head)::rest => max (valueBudget head) (armBudget rest)
  termination_by structural arms => arms

end

mutual
  def width (bank : Nat) : Expr → Nat
    | .var _ => max 1 bank
    | .lam body => width bank body
    | .app fn arg => 2 + width bank fn + width bank arg
    | .letE rhs body => width bank rhs + width bank body
    | .record fields => widths bank fields
    | .field recv _ => 1+width bank recv
    | .caseE lhs arms => width bank lhs + armWidths bank arms
    | _ => 0
  termination_by structural e => e

  def widths (bank : Nat) : List (Nat × Expr) → Nat
    | [] => 0
    | (_,head)::tail => width bank head+widths bank tail
  termination_by structural xs => xs
  def armWidths (bank : Nat) : List (Pattern × Expr) → Nat
    | [] => 0
    | (_,head)::tail => width bank head + armWidths bank tail
  termination_by structural xs => xs

end

def joinLet {n : Nat} (lhs rhs : Packet n) : Packet n :=
  ⟨rhs.body,lhs.bounds++rhs.bounds,lhs.needs++rhs.needs⟩

def firstFamily : List (Pattern × Expr) → Option Nat
  | [] => none
  | (.ctor f _ _,_)::_ => some f
  | _::tail => firstFamily tail

def enumHead (env : Env) (arms : List (Pattern × Expr)) : Option Nat := do
  let family ← firstFamily arms
  if ClosedCase.header env family arms then some family else none

theorem enumHead_checked (env : Env) (arms : List (Pattern × Expr)) (family : Nat)
    (actual : enumHead env arms = some family) : ClosedCase.header env family arms = true := by
  unfold enumHead at actual
  cases found : firstFamily arms with
  | none => simp [found] at actual
  | some was =>
    by_cases ready : ClosedCase.header env was arms = true
    · simp [found,ready] at actual
      subst was
      exact ready
    · simp [found,ready] at actual

def closedFrames (n : Nat) (vals : List MonoTy) : List (Frame n) :=
  vals.map (fun t => .mono (MonomorphicCtor.liftClosed t))

/-- The outer option is validation; the inner option separates a checked
nominal family from a nonempty list containing only default patterns. -/
def caseHead (env : Env) (arms : List (Pattern × Expr)) : Option (Option Nat) :=
  match firstFamily arms with
  | some f => if ClosedCase.header env f arms then some (some f) else none
  | none => if arms.isEmpty then none else some none

theorem caseHead_nominal (env : Env) (arms : List (Pattern × Expr)) (f : Nat)
    (h : caseHead env arms = some (some f)) : ClosedCase.header env f arms = true := by
  unfold caseHead at h
  cases first : firstFamily arms with
  | none => split at h <;> simp_all
  | some k =>
    by_cases valid : ClosedCase.header env k arms = true
    · simp [first,valid] at h
      subst k
      exact valid
    · simp [first,valid] at h

theorem caseHead_default (env : Env) (arms : List (Pattern × Expr))
    (h : caseHead env arms = some none) : firstFamily arms = none ∧ arms ≠ [] := by
  unfold caseHead at h
  cases first : firstFamily arms with
  | some k => split at h <;> simp_all
  | none => split at h <;> simp_all

theorem default_pat {arms : List (Pattern × Expr)} (all : firstFamily arms = none)
    {pat : Pattern} {body : Expr} (member : (pat,body) ∈ arms) :
    pat = .bind ∨ pat = .wildcard := by
  induction arms with
  | nil => simp at member
  | cons front tail ih =>
    rcases front with ⟨p,e⟩
    cases p <;> simp [firstFamily] at all
    all_goals
      rcases List.mem_cons.mp member with head | rest
      · cases head; simp
      · exact ih all rest

theorem header_has_family (env : Env) (family : Nat) {arms : List (Pattern × Expr)}
    (ok : ClosedCase.header env family arms = true) : (firstFamily arms).isSome = true := by
  cases f : firstFamily arms with
  | some k => rfl
  | none =>
    obtain ⟨⟨pat,body⟩,inside,tagged⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
    rcases default_pat f (body := body) inside with same | same
    all_goals subst pat; simp [ClosedCase.tagged] at tagged

/-- A closed payload has a declared type. A bare binder in default
mode instead receives the same symbolic scrutinee as all other binders. -/
def armCodes (env : Env) (mode : Option Nat) (pat : Pattern) : Option (List (Option MonoTy)) :=
  match mode with
  | some f => (ClosedCase.plan env f pat).map (fun codes => (ClosedCase.types codes).map some)
  | none => match pat with
    | .bind => some [none]
    | .wildcard => some []
    | .ctor .. => none

def caseInput {α : Type} (mode : Option Nat) (root : Ty α .producer) : Ty α .producer :=
  mode.elim root Ty.nominal

def codeTypes (root : MonoTy) (codes : List (Option MonoTy)) : List MonoTy :=
  codes.map (fun t => t.getD root)

def codeFrames {n : Nat} (root : Ty (Fin n) .producer) (codes : List (Option MonoTy)) : List (Frame n) :=
  codes.map fun t => .mono (t.elim root MonomorphicCtor.liftClosed)

theorem armCodes_matches (env : Env) (mode : Option Nat) (pat : Pattern)
    (root : MonoTy) (codes : List (Option MonoTy)) (h : armCodes env mode pat = some codes) :
    ClosedCase.Matches env.enums (caseInput mode root) pat (codeTypes root codes) := by
  cases mode with
  | none =>
    cases pat <;> simp only [armCodes,Option.some.injEq,reduceCtorEq] at h
    all_goals subst codes; rfl
  | some f =>
    cases found : ClosedCase.plan env f pat with
    | none => simp [armCodes,found] at h
    | some actual =>
      simp [armCodes,found] at h
      subst codes
      simpa [caseInput,codeTypes,List.map_map,Function.comp_def] using
        ClosedCase.plan_matches env f pat actual found

def unionArms {n : Nat} (head tail : Packet n) : Packet n :=
  ⟨.union head.body tail.body,head.bounds++tail.bounds,head.needs++tail.needs⟩

def enumPacket {n : Nat} (family : Nat) (source arms : Packet n) : Packet n :=
  ⟨arms.body,.subtype source.body (.nominal family)::(source.bounds++arms.bounds),source.needs++arms.needs⟩

def casePacket {n : Nat} (mode : Option Nat) (source arms : Packet n) : Packet n :=
  match mode with
  | none => joinLet source arms
  | some f => enumPacket f source arms

/-- Read a precompiled constrained value into a fresh allocation window;
the complete set of source-authored bounds travels with the output. -/
def boundedShift {n m : Nat} (start : Nat) (room : start+m≤n) (i : Fin m) : Fin n :=
  ⟨start+i.val,by have h := i.isLt; omega⟩

def boundedPacket {n : Nat} (rhs : Scheme) (start : Nat) (room : start+rhs.parameters≤n) : Packet n :=
  let move := boundedShift start room
  ⟨rhs.body.subst (fun _ i => .param (move i)),rhs.bounds.map (Apply.mapBound move),[]⟩

theorem bounded_body {n : Nat} (rhs : Scheme) (start : Nat) (room : start+rhs.parameters≤n)
    (a : Assignment n) :
    (boundedPacket rhs start room).body.subst a =
      rhs.body.subst (fun p i => a p (boundedShift start room i)) :=
  Apply.subst_rename _ _ _

theorem bounded_rows {n : Nat} (rhs : Scheme) (start : Nat) (room : start+rhs.parameters≤n)
    (a : Assignment n) :
    BoundModel a (boundedPacket rhs start room).bounds ↔
      BoundModel (fun p i => a p (boundedShift start room i)) rhs.bounds := by
  constructor
  · intro h b mem
    exact (Apply.holds_mapBound _ _ _).mp (h _ (List.mem_map_of_mem mem))
  · intro h b mem
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp mem
    exact (Apply.holds_mapBound _ _ _).mpr (h old seen)

mutual
  def emit {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n)) (start : Nat) : Expr → Option (Packet n)
    | .lit value => some ⟨Intro.literalBody value,[],[]⟩
    | .var i =>
      match frames[i]? with
      | some (.mono t) => some ⟨t,[],[]⟩
      | some (.captured k j) =>
        if room : start<n then
          let key : Fin n := ⟨start,room⟩
          some ⟨CapturedConstant.constantType k (.param key),[],[(j,.param key)]⟩
        else none
      | some (.encoded sig) =>
        if room : start+sig.parameters≤n ∧ sig.parameters≤bank then
          some ⟨renamedSignature sig start room.1,[],[]⟩
        else none
      | some (.bounded rhs) =>
        if room : start+rhs.parameters≤n ∧ rhs.parameters≤bank then
          some (boundedPacket rhs start room.1)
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
        match valueFrame env bank frames rhs with
        | none => none
        | some closure => emit env bank (closure::frames) start body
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
    | .ctor family tag => (MonomorphicCtor.code env family tag).map
        (fun ty => ⟨MonomorphicCtor.liftClosed ty,[],[]⟩)
    | .caseE lhs [(.wildcard,body)] =>
      match emit env bank frames start lhs with
      | none => none
      | some input =>
        (emit env bank frames (start+width bank lhs) body).map (joinLet input)
    | .caseE lhs [(.bind,body)] =>
      match emit env bank frames start lhs with
      | none => none
      | some input =>
        (emit env bank (.mono input.body::frames) (start+width bank lhs) body).map (joinLet input)
    | .caseE lhs arms => do
      let mode ← caseHead env arms
      let source ← emit env bank frames start lhs
      let packets ← emitArms env bank frames mode source.body (start+width bank lhs) arms
      some (casePacket mode source packets)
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
  def emitArms {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
      (mode : Option Nat) (source : Ty (Fin n) .producer) (start : Nat) :
      List (Pattern × Expr) → Option (Packet n)
    | [] => some ⟨.never,[],[]⟩
    | (pattern,term)::rest => do
      let codes ← armCodes env mode pattern
      let head ← emit env bank (codeFrames source codes ++ frames) start term
      let tail ← emitArms env bank frames mode source (start+width bank term) rest
      some (unionArms head tail)
  termination_by structural xs => xs

end

/-- The frame list has one element per source binder, whereas the demand
list has one element per enclosing lambda. Neither list is reconstructed
from the other's length. -/
abbrev BoundedRoot := Option (Expr × Scheme)

inductive ScopeAt {n : Nat} (env : Env) (root : BoundedRoot) (a : Assignment n) (demands : List Demand) :
    List (Frame n) → List Binding → Prop where
  | base : ScopeAt env root a demands [] (env.locals.map Binding.signature)
  | argument {d form rest ctx} : demands[form]? = some d →
      ScopeAt env root a demands rest ctx → ScopeAt env root a demands (.input form::rest) (.parameter d::ctx)
  | computed {code rest ctx} :
      ScopeAt env root a demands rest ctx → ScopeAt env root a demands (.mono code::rest) (.mono (code.subst a)::ctx)
  | encoded {rhs sig rest ctx} : ClosedValues.encode env rhs = some sig →
      ScopeAt env root a demands rest ctx → ScopeAt env root a demands (.encoded sig::rest) (.poly rhs ctx::ctx)
  | bounded {rhs scheme rest ctx} :
      root = some (rhs,scheme) → ScopeAt env root a demands rest ctx →
      ScopeAt env root a demands (.bounded scheme::rest)
        (.poly rhs (env.locals.map Binding.signature)::ctx)
  | captured {rhs saved rest ctx k i j owner} :
      0<k → rhs = CapturedConstant.abstraction k (.var (k+i)) →
      saved[i]? = some (.parameter owner) → demands[j]? = some owner →
      ScopeAt env root a demands rest ctx →
      ScopeAt env root a demands (.captured k j::rest) (.poly rhs saved::ctx)

abbrev Scope {n : Nat} (env : Env) := @ScopeAt n env none

theorem ScopeAt.shifted {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
    (input : Demand) : ScopeAt env root a (input::demands) (frames.map Frame.shift) ctx := by
  induction r with
  | base => exact .base
  | argument found scope ih => exact .argument found ih
  | computed scope ih => exact .computed ih
  | encoded proof scope ih => exact .encoded proof ih
  | bounded proof scope ih => exact .bounded proof ih
  | captured pos term read found scope ih => exact .captured pos term read found ih

theorem ScopeAt.closed {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (scope : ScopeAt env root a demands frames ctx)
    (types : List MonoTy) :
    ScopeAt env root a demands (closedFrames n types++frames) (types.map Binding.mono++ctx) := by
  induction types with
  | nil => exact scope
  | cons ty rest ih =>
    have eq := MonomorphicCtor.subst_lift_closed ty a
    change ScopeAt env root a demands (.mono (MonomorphicCtor.liftClosed ty)::(closedFrames n rest++frames))
      (.mono ty::(rest.map Binding.mono++ctx))
    simpa only [eq] using (ScopeAt.computed (code := MonomorphicCtor.liftClosed ty) ih)

theorem ScopeAt.codes {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (scope : ScopeAt env root a demands frames ctx)
    (scrutinee : Ty (Fin n) .producer) (slots : List (Option MonoTy)) :
    ScopeAt env root a demands (codeFrames scrutinee slots ++ frames)
      ((codeTypes (scrutinee.subst a) slots).map Binding.mono ++ ctx) := by
  induction slots with
  | nil => exact scope
  | cons t ts ih =>
    cases t with
    | none => exact .computed ih
    | some ty =>
      change ScopeAt env root a demands (.mono (MonomorphicCtor.liftClosed ty)::(codeFrames scrutinee ts++frames))
        (.mono ty::((codeTypes (scrutinee.subst a) ts).map Binding.mono++ctx))
      simpa only [MonomorphicCtor.subst_lift_closed ty a] using
        (ScopeAt.computed (code := MonomorphicCtor.liftClosed ty) ih)

theorem ScopeAt.lambda {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
    (input : Demand) : ScopeAt env root a (input::demands) (pushInput frames) (.parameter input::ctx) :=
  .argument rfl (r.shifted input)

theorem ScopeAt.input_read {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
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
  | computed r ih | encoded _ r ih | bounded _ r ih | captured _ _ _ _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame

theorem ScopeAt.mono_read {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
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
  | encoded _ r ih | bounded _ r ih | captured _ _ _ _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame

theorem ScopeAt.encoded_read {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
    (i : Nat) (sig : Signature) (atFrame : frames[i]? = some (.encoded sig)) :
    ∃ rhs captured, ctx[i]? = some (.poly rhs captured) ∧
      ClosedValues.encode env rhs = some sig := by
  induction r generalizing i with
  | base => simp at atFrame
  | argument found r ih | computed r ih | bounded _ r ih | captured _ _ _ _ r ih =>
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

theorem ScopeAt.captured_read {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
    (ix k j : Nat) (atFrame : frames[ix]? = some (.captured k j)) :
    ∃ rhs captured i owner, ctx[ix]? = some (.poly rhs captured) ∧
      0<k ∧ rhs = CapturedConstant.abstraction k (.var (k+i)) ∧
      captured[i]? = some (.parameter owner) ∧ demands[j]? = some owner := by
  induction r generalizing ix with
  | base => simp at atFrame
  | argument found r ih | computed r ih | encoded _ r ih | bounded _ r ih =>
    cases ix with
    | zero => simp at atFrame
    | succ ix => exact ih ix atFrame
  | captured positive shape physical owner r ih =>
    cases ix with
    | zero =>
      simp at atFrame
      obtain ⟨rfl,rfl⟩ := atFrame
      exact ⟨_,_,_,_,rfl,positive,shape,physical,owner⟩
    | succ ix => exact ih ix atFrame

theorem ScopeAt.input_present {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {locals : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (scope : ScopeAt env root a locals frames ctx)
    (i j : Nat) (seen : frames[i]? = some (.input j)) :
    ∃ input, locals[j]? = some input ∧ ctx[i]? = some (.parameter input) := by
  induction scope generalizing i with
  | base => simp at seen
  | argument found scope ih =>
    cases i with
    | zero =>
      simp at seen
      subst j
      exact ⟨_,found,rfl⟩
    | succ i => exact ih i seen
  | computed scope ih | encoded _ scope ih | bounded _ scope ih | captured _ _ _ _ scope ih =>
    cases i with
    | zero => simp at seen
    | succ i => exact ih i seen

theorem ScopeAt.bounded_read {n : Nat} {env : Env} {root : BoundedRoot}
    {a : Assignment n} {demands : List Demand} {frames : List (Frame n)} {ctx : List Binding}
    (r : ScopeAt env root a demands frames ctx)
    (i : Nat) (scheme : Scheme) (atFrame : frames[i]? = some (.bounded scheme)) :
    ∃ rhs, root = some (rhs,scheme) ∧
      ctx[i]? = some (.poly rhs (env.locals.map Binding.signature)) := by
  induction r generalizing i with
  | base => simp at atFrame
  | argument _ r ih | computed r ih | encoded _ r ih | captured _ _ _ _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => exact ih i atFrame
  | bounded origin r ih =>
    cases i with
    | zero =>
      simp at atFrame
      subst scheme
      exact ⟨_,origin,rfl⟩
    | succ i => exact ih i atFrame

theorem ScopeAt.adjoinValue {n : Nat} {env : Env} {root : BoundedRoot} {bank : Nat} {a : Assignment n} {locals : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (scope : ScopeAt env root a locals frames ctx)
    (rhs : Expr) (out : Frame n) (returned : valueFrame env bank frames rhs = some out) :
    ScopeAt env root a locals (out::frames) (.poly rhs ctx::ctx) ∧ ∃ t : MonoTy, LocalTyping env.enums ctx rhs t := by
  rcases valueFrame_shape env bank frames rhs out returned with ⟨sig,encoded,rfl⟩ | ⟨cap,capture,rfl⟩
  · exact ⟨.encoded encoded scope,ClosedValues.live env rhs sig ctx encoded⟩
  · obtain ⟨positive,shape,selected⟩ := captureProbe_shape frames rhs cap capture
    obtain ⟨owner,available,found⟩ := scope.input_present cap.physical cap.demand selected
    refine ⟨.captured positive shape found available scope,?_⟩
    obtain ⟨t,inst⟩ := AliasVariables.parameterLives env.enums owner
    have read := LocalTyping.var found inst
    rw [shape]
    exact ⟨_,CapturedConstant.raisedVariable env.enums cap.lambdas ctx cap.physical t read⟩

theorem ScopeAt.ambient_read {n : Nat} {env : Env} {root : BoundedRoot} {a : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (r : ScopeAt env root a demands frames ctx)
    (i : Nat) (atFrame : frames[i]? = none) :
    ctx[i]? = env.locals[i-frames.length]?.map Binding.signature := by
  induction r generalizing i with
  | base => simp
  | argument found r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => simpa using ih i atFrame
  | computed r ih | encoded _ r ih | bounded _ r ih | captured _ _ _ _ r ih =>
    cases i with
    | zero => simp at atFrame
    | succ i => simpa using ih i atFrame

end Yulang.Goal.MixedMono
