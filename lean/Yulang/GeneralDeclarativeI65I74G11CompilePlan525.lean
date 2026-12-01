import Yulang.GeneralDeclarativeI65I74G11ExplicitRows525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (B6MixedRhs401 MixedArg401 MixedArgs401)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWitnessConstructorModes357 (Use Mode readUse)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals (effectiveParameter childContext)
open GeneralDeclarativeWitnessSparseIntervals357 (names)
open GeneralCandidateInspection (Primitive)

def readPrimitivePlan525 {s : GeneralDeclarativeI65.State} {c : Bool} (n : Nat)
    (next : (p : Pattern) → Option (B6MixedRhs401 s c p)) :
    (args : List Pattern) → (u : Use s.current.environment n args.length) → (op : Primitive) →
    u.mode = .primitive op → Option (B6MixedRhs401 s c (.app n args))
  | [],u,.scalar base,h => some (.scalar n base u h)
  | [],u,.emptyRecord,h => some (.emptyRecord n u h)
  | [],u,.exactEmpty,h => some (.exactEmpty n u h)
  | [a,b],u,.pair,h => do pure (.pair n u h (← next a) (← next b))
  | _,_,_,_ => none

mutual
  /-- This compiler only constructs B6 annotations of the existing language.
It neither supplies lexical capture names nor chooses the elected frame. -/
  def compileRhsPlan525 (s : GeneralDeclarativeI65.State) :
      Nat → (c : Bool) → (p : Pattern) → Option (B6MixedRhs401 s c p)
    | 0,_,_ => none
    | _+1,_,.var n => some (.binder n ())
    | fuel+1,c,.record label a b => do
      pure (.record label (← compileRhsPlan525 s fuel c a) (← compileRhsPlan525 s fuel c b))
    | fuel+1,c,.variant tag t =>
      (compileRhsPlan525 s fuel c t).map (.variant tag)
    | fuel+1,c,.join a b => do
      pure (.join (← compileRhsPlan525 s fuel c a) (← compileRhsPlan525 s fuel c b))
    | fuel+1,c,.app n args => do
      let u ← readUse s.current.environment n args.length
      match m : u.mode with
      | .primitive op => readPrimitivePlan525 n (compileRhsPlan525 s fuel c) args u op m
      | .invariant | .declared _ =>
        match exact : names u.mode args.length with
        | none => none
        | some params =>
          if table : s.modes[n]? = some params then
            (compileArgsPlan525 s fuel c params args).map (.declaredApp n u exact table)
          else none
  def compileArgPlan525 (s : GeneralDeclarativeI65.State) :
      Nat → (c : Bool) → (param : Parameter) → (p : Pattern) →
        Option (MixedArg401 s (fun _ _ => Unit) c param p)
    | 0,_,_,_ => none
    | _+1,c,param,.var n =>
      if value : param.kind = .value then
        if inv : (effectiveParameter c param).variance = .invariant then
          some (.valueInterval n value inv ())
        else some (.valuePoint n value inv ())
      else if row : param.kind = .row then
        if inv : (effectiveParameter c param).variance = .invariant then
          some (.rowInterval n row inv ())
        else some (.rowPoint n row inv ())
      else none
    | fuel+1,c,param,.app n args =>
      if value : param.kind = .value then
        (compileRhsPlan525 s fuel (childContext c param) (.app n args)).map (.valueTree value (by intro _ h; cases h))
      else none
    | fuel+1,c,param,.record l a b =>
      if value : param.kind = .value then
        (compileRhsPlan525 s fuel (childContext c param) (.record l a b)).map (.valueTree value (by intro _ h; cases h))
      else none
    | fuel+1,c,param,.variant tag x =>
      if value : param.kind = .value then
        (compileRhsPlan525 s fuel (childContext c param) (.variant tag x)).map (.valueTree value (by intro _ h; cases h))
      else none
    | fuel+1,c,param,.join a b =>
      if value : param.kind = .value then
        (compileRhsPlan525 s fuel (childContext c param) (.join a b)).map (.valueTree value (by intro _ h; cases h))
      else none
  def compileArgsPlan525 (s : GeneralDeclarativeI65.State) :
      Nat → (c : Bool) → (params : List Parameter) → (ps : List Pattern) →
        Option (MixedArgs401 s (fun _ _ => Unit) c params ps)
    | 0,_,_,_ => none
    | _+1,_,[],[] => some .nil
    | fuel+1,c,param::params,p::ps => do
      pure (.cons (← compileArgPlan525 s fuel c param p) (← compileArgsPlan525 s fuel c params ps))
    | _+1,_,_,_ => none
end

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
