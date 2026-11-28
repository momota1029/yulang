import Yulang.GeneralDeclarativeI65I74G06RecursiveWhere499

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open Core.PresenceGeneration (TyTerm RowTerm)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarativeWitnessSparseIntervals357 (names)
open GeneralDeclarativeWitnessModeCoverage357 (pattern pattern_exact)
open PresenceNormalForm (Atom)

def g06ValueBinding499 (s : GeneralDeclarativeI65.State) (c : Capture) (lo hi : TyTerm Nat) : Bool :=
  decide ((Atom.tyLe lo (.var c.lower) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.tyLe (.var c.lower) lo : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.tyLe hi (.var c.upper) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.tyLe (.var c.upper) hi : Atom Nat) ∈ s.current.ordinary.normal.ordinary)

def g06RowBinding499 (s : GeneralDeclarativeI65.State) (c : Capture) (lo hi : RowTerm Nat) : Bool :=
  decide ((Atom.rowLe lo (.var c.lower) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.rowLe (.var c.lower) lo : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.rowLe hi (.var c.upper) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
    (Atom.rowLe (.var c.upper) hi : Atom Nat) ∈ s.current.ordinary.normal.ordinary)

theorem g06_native_value_has_exact_four_ordinary_atoms499
    (s : GeneralDeclarativeI65.State) (c : Capture) (lo hi : TyTerm Nat) :
    g06ValueBinding499 s c lo hi = true ↔ ValueBind s c lo hi := by
  simp only [g06ValueBinding499,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩

theorem g06_native_row_has_exact_four_ordinary_atoms499
    (s : GeneralDeclarativeI65.State) (c : Capture) (lo hi : RowTerm Nat) :
    g06RowBinding499 s c lo hi = true ↔ RowBind s c lo hi := by
  simp only [g06RowBinding499,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩

mutual
/-- Read only original endpoints. The dependent result is an existing
`DeepRead`, not a simultaneous model or a fresh placement choice. -/
def replayG06Deep499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) :
    Nat → (context : Bool) → (p : Pattern) → (lo hi : Endpoint Nat) →
      Option (Σ found, DeepRead s capture context p lo hi found)
  | 0,_,_,_,_ => none
  | _+1,_,.var n,.ordinary lo,.ordinary hi =>
    if yes : g06ValueBinding499 s (capture n) lo hi = true then
      some ⟨[.value n lo hi],.bind ((g06_native_value_has_exact_four_ordinary_atoms499 ..).mp yes)⟩
    else none
  | fuel+1,ctx,.app key ps,.nominal k ls,.nominal j hs => do
    if equal : k = key ∧ j = key then
      let use ← readUse s.current.environment key ps.length
      match known : names use.mode ps.length with
      | none => none
      | some params =>
        if place : s.modes[key]? = some params then do
          let result ← replayG06DeepArgs499 s capture fuel ctx params ps ls hs
          have d := DeepRead.nominal use known place result.2
          return ⟨result.1,equal.1.symm ▸ equal.2.symm ▸ d⟩
        else none
    else none
  | _,_,_,_,_ => none
termination_by structural f _ _ _ _ => f

def replayG06DeepArgs499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) :
    Nat → (context : Bool) → (parameters : List Parameter) → (ps : List Pattern) →
      (lo hi : List (Argument Nat)) → Option (Σ found, DeepArguments s capture context parameters ps lo hi found)
  | 0,_,_,_,_,_ => none
  | _+1,_,[],[],[],[] => some ⟨[],.nil⟩
  | fuel+1,context,param::params,p::ps,l::ls,h::hs => do
    let first ← replayG06DeepArg499 s capture fuel (childContext context param)
      (effectiveParameter context param) p l h
    let rest ← replayG06DeepArgs499 s capture fuel context params ps ls hs
    return ⟨first.1 ++ rest.1,.cons first.2 rest.2⟩
  | _,_,_,_,_,_ => none
termination_by structural f _ _ _ _ _ => f

def replayG06DeepArg499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) :
    Nat → (context : Bool) → (parameter : Parameter) → (p : Pattern) →
      (lo hi : Argument Nat) → Option (Σ found, DeepArgument s capture context parameter p lo hi found)
  | 0,_,_,_,_,_ => none
  | f+1,ctx,⟨.value,.covariant⟩,p,.inl (.point l),.inl (.point h) => do
    let result ← replayG06Deep499 s capture f ctx p l h
    return ⟨result.1,.covariantValue result.2⟩
  | f+1,ctx,⟨.value,.contravariant⟩,p,.inl (.point l),.inl (.point h) => do
    let result ← replayG06Deep499 s capture f ctx p h l
    return ⟨result.1,.contravariantValue result.2⟩
  | f+1,ctx,⟨.value,.invariant⟩,p,.inl l,.inl h => do
    let first ← replayG06Deep499 s capture f ctx p l.lower l.upper
    let last ← replayG06Deep499 s capture f ctx p h.lower h.upper
    return ⟨first.1 ++ last.1,.invariantValue first.2 last.2⟩
  | _+1,_,⟨.value,.unused⟩,p,.inl _,.inl _ =>
    if good : pattern s.current.environment p = true then
      some ⟨[],.unusedValue ((pattern_exact ..).mp good)⟩
    else none
  | _+1,_,⟨.row,.covariant⟩,.var n,.inr (.point lo),.inr (.point hi) =>
    if yes : g06RowBinding499 s (capture n) lo hi = true then
      some ⟨[.row n lo hi],.covariantRow ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mp yes)⟩
    else none
  | _+1,_,⟨.row,.contravariant⟩,.var n,.inr (.point lo),.inr (.point hi) =>
    if yes : g06RowBinding499 s (capture n) hi lo = true then
      some ⟨[.row n hi lo],.contravariantRow ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mp yes)⟩
    else none
  | _+1,_,⟨.row,.invariant⟩,.var n,.inr lo,.inr hi =>
    if yes : g06RowBinding499 s (capture n) lo.lower lo.upper = true ∧
        g06RowBinding499 s (capture n) hi.lower hi.upper = true then
      some ⟨[.row n lo.lower lo.upper,.row n hi.lower hi.upper],
        .invariantRow ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mp yes.1)
          ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mp yes.2)⟩
    else none
  | _+1,_,⟨.row,.unused⟩,p,.inr _,.inr _ =>
    if good : pattern s.current.environment p = true then
       some ⟨[],.unusedRow ((pattern_exact ..).mp good)⟩
    else none
  | _,_,_,_,_,_ => none
termination_by structural f _ _ _ _ _ => f
end

def checkG06Deep499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (fuel : Nat) (context : Bool) (p : Pattern) (lo hi : Endpoint Nat) : Bool :=
  (replayG06Deep499 s capture fuel context p lo hi).isSome

theorem checked_g06_native_deep_retains_exact_model_free_binding499
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture} {fuel ctx pat lo hi}
    (h : checkG06Deep499 s capture fuel ctx pat lo hi = true) :
    ∃ found, Nonempty (DeepRead s capture ctx pat lo hi found) := by
  unfold checkG06Deep499 at h
  cases hRun : replayG06Deep499 s capture fuel ctx pat lo hi with
  | none => simp [hRun] at h
  | some actual => exact ⟨actual.1,⟨actual.2⟩⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
