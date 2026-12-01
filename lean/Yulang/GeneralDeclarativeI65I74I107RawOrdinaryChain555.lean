import Yulang.GeneralDeclarativeI65I74I107PinnedSourceCentre554

namespace Yulang.I107FixedGoals550

open Core.PresenceGeneration (TyTerm)
open CommonRecursiveNominalIntervals (Obligation)
open PresenceNormalForm (Atom)
open GeneralDeclarativeI65 (State Model Fits)
open CommonNominalFullCarrier (Subtype subtype_refl subtype_trans)

def readWrittenOrdinaryChain555 (s : State) : TyTerm Nat → List Nat → Option (TyTerm Nat)
  | lo,[] => some lo
  | lo,j::js =>
    match s.current.ordinary.normal.ordinary[j]? with
    | some (.tyLe first next) => if first = lo then readWrittenOrdinaryChain555 s next js else none
    | _ => none

inductive WrittenOrdinaryChain555 (s : State) : TyTerm Nat → List Nat → TyTerm Nat → Prop where
  | nil (a) : WrittenOrdinaryChain555 s a [] a
  | cons {a b c j rem} :
      s.current.ordinary.normal.ordinary[j]? = some (.tyLe a b) →
      WrittenOrdinaryChain555 s b rem c → WrittenOrdinaryChain555 s a (j::rem) c

theorem raw_subtype_chain_reads_exactly_ordered_original_facts555
    (s : State) (a c : TyTerm Nat) (w : List Nat) :
    readWrittenOrdinaryChain555 s a w = some c ↔ WrittenOrdinaryChain555 s a w c := by
  constructor
  · induction w generalizing a with
    | nil =>
      intro h
      have e : a = c := Option.some.inj h
      subst c
      exact .nil _
    | cons j js ih =>
      intro h
      unfold readWrittenOrdinaryChain555 at h
      split at h
      · rename_i first next pos
        split at h
        · rename_i same
          subst first
          exact .cons pos (ih next h)
        · cases h
      · cases h
  · intro h
    induction h with
    | nil => rfl
    | cons read _ ih => simp [readWrittenOrdinaryChain555,read,ih]

theorem a_chain_of_original_subtype_facts_has_model_meaning555
    {s : State} {a c : TyTerm Nat} {w : List Nat}
    (chain : WrittenOrdinaryChain555 s a w c) (m : Model) (fit : Fits s m) :
    Subtype (OrdinaryTyAt552 m.assignment a) (OrdinaryTyAt552 m.assignment c) := by
  induction chain with
  | nil => exact subtype_refl _
  | cons read _ ih => exact subtype_trans (fit.1.1.1.1 _ (List.mem_of_getElem? read)) ih

def chosenOrdinaryChainLeaf555 (s : State) : Obligation Nat → List Nat → Prop
  | .value (.ordinary a) (.ordinary c),w => WrittenOrdinaryChain555 s a w c
  | _,_ => False

def checkChosenOrdinaryChainLeaf555 (s : State) : Obligation Nat → List Nat → Bool
  | .value (.ordinary a) (.ordinary c),w => decide (readWrittenOrdinaryChain555 s a w = some c)
  | _,_ => false

theorem the_chain_leaf_checker_reads_only_original_ordinary_subtyping_facts555
    (s : State) (o : Obligation Nat) (w : List Nat) :
    checkChosenOrdinaryChainLeaf555 s o w = true ↔ chosenOrdinaryChainLeaf555 s o w := by
  cases o with
  | row a b => simp [checkChosenOrdinaryChainLeaf555,chosenOrdinaryChainLeaf555]
  | value a b =>
    cases a <;> cases b <;> simp [checkChosenOrdinaryChainLeaf555,chosenOrdinaryChainLeaf555,
      raw_subtype_chain_reads_exactly_ordered_original_facts555]

def ordinaryChainSupply555 : G20OrdinarySupply where
  leaf := chosenOrdinaryChainLeaf555
  test := checkChosenOrdinaryChainLeaf555
  exact := the_chain_leaf_checker_reads_only_original_ordinary_subtyping_facts555
  valueMeaning _ _ _ _ h m fit _ := .ordinary (a_chain_of_original_subtype_facts_has_model_meaning555 h m fit)
  rowMeaning _ _ _ _ h := False.elim h

end Yulang.I107FixedGoals550
