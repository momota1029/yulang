import Yulang.GeneralDeclarativeI65I74G21AuthoredKindInput535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeI65 (State Request Origin)

def scalarArgument (b : Inference.Base) : Argument Nat := .inl (.point (.ordinary (.base b)))

def baseOf : Argument Nat → Option Inference.Base
  | .inl (.point (.ordinary (.base b))) => some b
  | _ => none

theorem read_base_is_exact {a : Argument Nat} {b : Inference.Base} :
    baseOf a = some b ↔ a = scalarArgument b := by
  constructor
  · intro h
    cases a with
    | inr => simp [baseOf] at h
    | inl p =>
      cases p with
      | interval => simp [baseOf] at h
      | point e =>
        cases e with
        | nominal => simp [baseOf] at h
        | ordinary t =>
          cases t with
          | base x =>
            change some x = some b at h
            cases Option.some.inj h
            rfl
          | _ => simp [baseOf] at h
  · rintro rfl
    rfl

def authoredBase (e : Environment) (key : Nat) : Option Inference.Base :=
  match readUse e key 0 with
  | some u =>
    match u.mode with
    | .primitive (.scalar b) => some b
    | _ => none
  | none => none

theorem read_authored_base_is_exact {e key b} :
    authoredBase e key = some b ↔
      ∃ u : Use e key 0, readUse e key 0 = some u ∧ u.mode = .primitive (.scalar b) := by
  constructor
  · intro ok
    cases hr : readUse e key 0 with
    | none => simp [authoredBase,hr] at ok
    | some u =>
      refine ⟨u,rfl,?_⟩
      cases hm : u.mode with
      | primitive p =>
        cases p with
        | scalar a =>
          have h : a = b := by simpa [authoredBase,hr,hm] using ok
          simp only [h]
        | _ => simp [authoredBase,hr,hm] at ok
      | _ => simp [authoredBase,hr,hm] at ok
  · rintro ⟨u,found,mode⟩
    simp [authoredBase,found,mode]

def scalarFrom (e : Environment) (written : Pattern) : Option Inference.Base :=
  match written with
  | .app key [] => authoredBase e key
  | _ => none

def checkScalarSite (e : Environment) (table : Registry) (outer arity : Nat)
    (l r : Endpoint Nat) (slot : Site) (written : Pattern) (b : Inference.Base) : Bool :=
  checkSite e table outer arity l r slot && (slot.parameter.variance != .unused) &&
    decide (scalarFrom e written = some b) &&
    decide ((atPosition outer slot.ordinal l).bind baseOf = some b) &&
    decide ((atPosition outer slot.ordinal r).bind baseOf = some b)

private theorem base_at_position_exact {key i e b} :
    (atPosition key i e).bind baseOf = some b ↔ atPosition key i e = some (scalarArgument b) := by
  cases h : atPosition key i e with
  | none => simp
  | some arg => simp [read_base_is_exact]

theorem exact_checked_rigid_scalar_scope {e table outer arity l r slot written b} :
    checkScalarSite e table outer arity l r slot written b = true ↔
    checkSite e table outer arity l r slot = true ∧ slot.parameter.variance ≠ .unused ∧
      (∃ key, written = .app key [] ∧
        ∃ u : Use e key 0, readUse e key 0 = some u ∧ u.mode = .primitive (.scalar b)) ∧
      atPosition outer slot.ordinal l = some (scalarArgument b) ∧
      atPosition outer slot.ordinal r = some (scalarArgument b) := by
  have p : scalarFrom e written = some b ↔
      ∃ key, written = .app key [] ∧
        ∃ u : Use e key 0, readUse e key 0 = some u ∧ u.mode = .primitive (.scalar b) := by
    cases written with
    | app key xs => cases xs <;> simp [scalarFrom,read_authored_base_is_exact]
    | _ => simp [scalarFrom]
  simp [checkScalarSite,base_at_position_exact,p,and_assoc]

def checkScalarWritten (s : State) (l r : Origin) (slot : Site) (written : Pattern)
    (b : Inference.Base) : Bool :=
  match written with
  | .app k args =>
    match args[slot.ordinal]? with
    | some leaf => checkScalarSite s.current.environment s.modes k args.length
        l.endpoint r.endpoint slot leaf b
    | none => false
  | _ => false

def checkOriginalScalar (s : State) (q : Request) (w : OriginalKindWire)
    (slot : Site) (b : Inference.Base) : Bool :=
  match readOriginalKindInput s q w with
  | some a => checkScalarWritten s a.left a.right slot a.written b
  | none => false

theorem checked_rigid_scalar_is_unique_at_an_original_site
    {e table outer arity l r slot written b c}
    (hb : checkScalarSite e table outer arity l r slot written b = true)
    (hc : checkScalarSite e table outer arity l r slot written c = true) : b = c := by
  have first := (exact_checked_rigid_scalar_scope.mp hb).2.2.2.1
  have last := (exact_checked_rigid_scalar_scope.mp hc).2.2.2.1
  have eq := Option.some.inj (first.symm.trans last)
  exact Option.some.inj (congrArg baseOf eq)

theorem checked_original_scalar_has_the_exact_source_and_both_model_readbacks
    {s q w slot b} (ok : checkOriginalScalar s q w slot b = true)
    (m : GeneralDeclarativeI65.Model) (fit : GeneralDeclarativeI65.Fits s m) :
    ∃ a : OriginalKindInput s q w, ∃ outer args leafKey,
      a.written = .app outer args ∧ args[slot.ordinal]? = some (.app leafKey []) ∧
      authoredBase s.current.environment leafKey = some b ∧
      atPosition outer slot.ordinal a.left.endpoint = some (scalarArgument b) ∧
      atPosition outer slot.ordinal a.right.endpoint = some (scalarArgument b) ∧
      m.nativeSyntax a.input.lower = some a.left.endpoint ∧
      m.nativeSyntax a.input.upper = some a.right.endpoint := by
  unfold checkOriginalScalar at ok
  cases original : readOriginalKindInput s q w with
  | none => simp [original] at ok
  | some a =>
    have tested : checkScalarWritten s a.left a.right slot a.written b = true := by
      simpa only [original] using ok
    cases written : a.written with
    | app outer args =>
      rw [written] at tested
      cases h : args[slot.ordinal]? with
      | none => simp [checkScalarWritten,h] at tested
      | some child =>
        have seen : checkScalarSite s.current.environment s.modes outer args.length
            a.left.endpoint a.right.endpoint slot child b = true := by
          simpa only [checkScalarWritten,h] using tested
        obtain ⟨_,_,⟨leafKey,leaf,source⟩,l,r⟩ := exact_checked_rigid_scalar_scope.mp seen
        exact ⟨a,outer,args,leafKey,written,h.trans (congrArg some leaf),
          read_authored_base_is_exact.mpr source,l,r,
          original_kind_input_reads_both_native_sides_in_every_model a m fit⟩
    | _ => simp [checkScalarWritten,written] at tested

end Yulang.G21OriginalKind535
