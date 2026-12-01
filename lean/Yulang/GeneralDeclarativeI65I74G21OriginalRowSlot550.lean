import Yulang.GeneralDeclarativeI65I74G21TypedLeafSupply550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Argument childContext effectiveParameter)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerivesArgument)
open Yulang.G21OriginalKind535

def originalCovariantRowSlot21 (s : State) (raw : Pattern) (st : Site) :
    Argument Nat → Argument Nat → List Nat → Prop
  | .inr (.point a),.inr (.point b),[name,index] =>
    st.parameter = ⟨.row,.covariant⟩ ∧ raw = .var name ∧
    s.current.ordinary.normal.ordinary[index]? = some (.rowLe a b)
  | _,_,_ => False

def checkOriginalCovariantRowSlot21 (s : State) (raw : Pattern) (st : Site) :
    Argument Nat → Argument Nat → List Nat → Bool
  | .inr (.point a),.inr (.point b),[name,index] =>
    decide (st.parameter = ⟨.row,.covariant⟩ ∧ raw = .var name ∧
    s.current.ordinary.normal.ordinary[index]? = some (.rowLe a b))
  | _,_,_ => false

set_option linter.unusedSimpArgs false in
theorem covariant_row_wire_reads_the_written_binder_and_the_exact_original_row_fact
    (s : State) (raw : Pattern) (st : Site) (a b : Argument Nat) (wire : List Nat) :
    checkOriginalCovariantRowSlot21 s raw st a b wire = true ↔ originalCovariantRowSlot21 s raw st a b wire := by
  cases a <;> cases b <;> try simp [checkOriginalCovariantRowSlot21,originalCovariantRowSlot21]
  case inr.inr a b =>
    cases a <;> cases b <;> try simp [checkOriginalCovariantRowSlot21,originalCovariantRowSlot21]
    case point.point a b =>
      cases wire with
      | nil => simp [checkOriginalCovariantRowSlot21,originalCovariantRowSlot21]
      | cons n ns =>
        cases ns with
        | nil => simp [checkOriginalCovariantRowSlot21,originalCovariantRowSlot21]
        | cons i rest => cases rest <;> simp [checkOriginalCovariantRowSlot21,originalCovariantRowSlot21]

theorem an_original_row_wire_is_sound_without_reinterpreting_a_value_at_the_same_number
    (s : State) (raw : Pattern) (st : Site) (a b : Argument Nat) (wire : List Nat)
    (ok : originalCovariantRowSlot21 s raw st a b wire) (m : Model) (fit : Fits s m) :
    ContextDerivesArgument s.modes m.assignment
      (childContext false st.parameter) (effectiveParameter false st.parameter) a b := by
  unfold originalCovariantRowSlot21 at ok
  split at ok
  next a b name index =>
    obtain ⟨mode,written,found⟩ := ok
    cases st with
    | mk i param =>
      change param = ⟨.row,.covariant⟩ at mode
      cases mode
      have holds := fit.1.1.1.1 _ (List.mem_of_getElem? found)
      exact .covariantRow holds
  next => cases ok

def scopedMixedPayloadSupply21 : G21SlotSupply where
  written s _ raw st a b w := basicPositionMeaning21 s raw st a b w ∨ originalCovariantRowSlot21 s raw st a b w
  test s _ raw st a b w := checkBasicPosition21 s raw st a b w || checkOriginalCovariantRowSlot21 s raw st a b w
  exact s _ raw st a b w := by
    simp [basic_unused_and_literal_slot_codes_are_exact_independent_of_the_other_positions,
      covariant_row_wire_reads_the_written_binder_and_the_exact_original_row_fact]
  semantics s _ raw st a b w ok m fit :=
    ok.elim (fun found => basic_slot_receipts_keep_real_literal_meaning_or_skip_only_declared_unused s raw st a b w found m)
      (fun found => an_original_row_wire_is_sound_without_reinterpreting_a_value_at_the_same_number s raw st a b w found m fit)

end Yulang.I107FixedGoals550
