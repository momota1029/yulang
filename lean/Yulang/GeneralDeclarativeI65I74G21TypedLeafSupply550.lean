import Yulang.GeneralDeclarativeI65I74G21CheckWholeInput550
import Yulang.GeneralDeclarativeI65I74G21RigidScalar535

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Argument childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerivesArgument ContextDerives)
open Yulang.G21OriginalKind535

def basicPositionMeaning21 (s : State) (raw : Pattern) (st : Site)
    (a b : Argument Nat) : List Nat → Prop
  | [0] => st.parameter.variance = .unused ∧
    physicalKind a = st.parameter.kind ∧ physicalKind b = st.parameter.kind
  | [1] => ∃ c, scalarFrom s.current.environment raw = some c ∧
    st.parameter.kind = .value ∧ baseOf a = some c ∧ baseOf b = some c
  | _ => False

def checkBasicPosition21 (s : State) (raw : Pattern) (st : Site)
    (a b : Argument Nat) : List Nat → Bool
  | [0] => decide (st.parameter.variance = .unused ∧
    physicalKind a = st.parameter.kind ∧ physicalKind b = st.parameter.kind)
  | [1] =>
    match scalarFrom s.current.environment raw with
    | some c => decide (st.parameter.kind = .value ∧ baseOf a = some c ∧ baseOf b = some c)
    | none => false
  | _ => false

theorem basic_unused_and_literal_slot_codes_are_exact_independent_of_the_other_positions
    (s : State) (raw : Pattern) (st : Site) (a b : Argument Nat) (wire : List Nat) :
    checkBasicPosition21 s raw st a b wire = true ↔ basicPositionMeaning21 s raw st a b wire := by
  cases wire with
  | nil => simp [checkBasicPosition21,basicPositionMeaning21]
  | cons n rest =>
    cases rest with
    | cons k rest =>
      cases n <;> simp [checkBasicPosition21,basicPositionMeaning21]
    | nil =>
      cases n with
      | zero => simp [checkBasicPosition21,basicPositionMeaning21]
      | succ n =>
        cases n with
        | zero => cases h : scalarFrom s.current.environment raw <;>
            simp [checkBasicPosition21,basicPositionMeaning21,h]
        | succ _ => simp [checkBasicPosition21,basicPositionMeaning21]

theorem basic_slot_receipts_keep_real_literal_meaning_or_skip_only_declared_unused
    (s : State) (raw : Pattern) (st : Site) (a b : Argument Nat) (wire : List Nat)
    (read : basicPositionMeaning21 s raw st a b wire) (m : Model) :
    ContextDerivesArgument s.modes m.assignment
      (childContext false st.parameter) (effectiveParameter false st.parameter) a b := by
  cases wire with
  | nil => cases read
  | cons n rest =>
    cases rest with
    | cons k rest =>
      cases n with
      | zero => cases read
      | succ n => cases n <;> cases read
    | nil =>
      cases n with
      | zero =>
        obtain ⟨variance,ha,hb⟩ := read
        cases st with
        | mk i p =>
          cases p with
          | mk kind v =>
            change v = .unused at variance
            cases variance
            cases a <;> cases b <;> cases kind <;> simp [physicalKind] at ha hb
            · exact .unusedValue _ _ _
            · exact .unusedRow _ _ _
      | succ n =>
        cases n with
        | succ _ => cases read
        | zero =>
          obtain ⟨base,_,kind,first,last⟩ := read
          have ae := read_base_is_exact.mp first
          have be := read_base_is_exact.mp last
          cases ae
          cases be
          cases st with
          | mk i p =>
            cases p with
            | mk k v =>
              change k = .value at kind
              cases kind
              have reflexive (c : Bool) : ContextDerives s.modes m.assignment c
                    (.ordinary (.base base)) (.ordinary (.base base)) :=
                .ordinary (CommonNominalFullCarrier.subtype_refl _)
              cases v
              · exact .covariantValue (reflexive _)
              · exact .contravariantValue (reflexive _)
              · exact .invariantValue (reflexive _) (reflexive _) (reflexive _) (reflexive _)
              · exact .unusedValue _ _ _

end Yulang.I107FixedGoals550
