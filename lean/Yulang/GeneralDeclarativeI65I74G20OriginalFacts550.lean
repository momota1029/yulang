import Yulang.GeneralDeclarativeI65I74G20CheckerSound550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Fits)
open CommonRecursiveNominalIntervals (Obligation)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

def representsOriginalOrdinaryLeaf (s : State) : Obligation Nat → List Nat → Prop
  | .value (.ordinary a) (.ordinary b),[i] =>
      s.current.ordinary.normal.ordinary[i]? = some (.tyLe a b)
  | _,_ => False

def checkOriginalOrdinaryLeaf (s : State) : Obligation Nat → List Nat → Bool
  | .value (.ordinary a) (.ordinary b),[i] =>
      decide (s.current.ordinary.normal.ordinary[i]? = some (.tyLe a b))
  | _,_ => false

theorem an_explicit_ordinary_crossing_reads_its_exact_original_fact
    (s : State) (ob : Obligation Nat) (wire : List Nat) :
    checkOriginalOrdinaryLeaf s ob wire = true ↔ representsOriginalOrdinaryLeaf s ob wire := by
  cases wire with
  | nil => cases ob with
    | row _ _ => simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]
    | value a b => cases a <;> cases b <;> simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]
  | cons i tail =>
    cases tail with
    | nil =>
      cases ob with
      | row _ _ => simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]
      | value a b => cases a <;> cases b <;> simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]
    | cons j rest => cases ob with
      | row _ _ => simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]
      | value a b => cases a <;> cases b <;> simp [checkOriginalOrdinaryLeaf,representsOriginalOrdinaryLeaf]

theorem an_explicit_original_fact_is_semantic_in_every_fitting_model
    (s : State) (a b : Core.PresenceGeneration.TyTerm Nat) (wire : List Nat)
    (raw : representsOriginalOrdinaryLeaf s (.value (.ordinary a) (.ordinary b)) wire)
    (m : GeneralDeclarativeI65.Model) (fit : Fits s m) (c : Bool) :
    ContextDerives s.modes m.assignment c (.ordinary a) (.ordinary b) := by
  cases wire with
  | nil => cases raw
  | cons i rest =>
    cases rest with
    | nil =>
      have member : PresenceNormalForm.Atom.tyLe a b ∈ s.current.ordinary.normal.ordinary :=
        List.mem_of_getElem? raw
      exact .ordinary (fit.1.1.1.1 _ member)
    | cons j tail => cases raw

def originalOrdinaryFacts20 : G20OrdinarySupply where
  leaf := representsOriginalOrdinaryLeaf
  test := checkOriginalOrdinaryLeaf
  exact := an_explicit_ordinary_crossing_reads_its_exact_original_fact
  valueMeaning := an_explicit_original_fact_is_semantic_in_every_fitting_model
  rowMeaning _ _ _ _ no := False.elim no

end Yulang.I107FixedGoals550
