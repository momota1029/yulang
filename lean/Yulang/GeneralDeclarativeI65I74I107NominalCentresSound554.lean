import Yulang.GeneralDeclarativeI65I74I107ConcreteCentreCarrier554
import Yulang.GeneralDeclarativeWitnessFullIntervals357

namespace Yulang.I107FixedGoals550.NominalCentresSound554

open Core.PresenceGeneration (TyTerm)
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives ContextDerivesArgument ContextDerivesArguments)
open ConcreteCentreCarrier554 (Assignment)

abbrev OrdinaryWindow := TyTerm Nat × TyTerm Nat

def invariantParameter554 : Parameter := ⟨.value,.invariant⟩

private def evaluate (m : Assignment) (x : TyTerm Nat) :=
  x.eval CommonNominalFullCarrier.model m

def encodeOrdinaryArg554 (w : OrdinaryWindow) : Argument Nat :=
  .inl (.interval (.ordinary w.1) (.ordinary w.2))

def invariantDeclaration554 (n : Nat) :=
  List.replicate n invariantParameter554

def invariantArguments554 : (n : Nat) → (Fin n → OrdinaryWindow) → List (Argument Nat)
  | 0, _ => []
  | n+1, row => encodeOrdinaryArg554 (row 0) :: invariantArguments554 n (fun k => row k.succ)

def invariantNominal554 {n : Nat} (name : Nat) (row : Fin n → OrdinaryWindow) : Endpoint Nat :=
  .nominal name (invariantArguments554 n row)

def pairCrossAt554 (m : Assignment) (a b : OrdinaryWindow) : Prop :=
  ∀ x ∈ [a,b], ∀ y ∈ [a,b], CommonNominalFullCarrier.Subtype (evaluate m x.1) (evaluate m y.2)

private theorem ordinary_invariant_argument_iff_pair_cross554
    (reg : Registry) (m : Assignment) (context : Bool) (a b : OrdinaryWindow) :
    ContextDerivesArgument reg m context invariantParameter554
      (encodeOrdinaryArg554 a) (encodeOrdinaryArg554 b) ↔ pairCrossAt554 m a b := by
  constructor
  · intro ab
    cases ab with
    | invariantValue aa bb ab ba =>
      intro x hx y hy
      have hx' : x = a ∨ x = b := by simpa using hx
      have hy' : y = a ∨ y = b := by simpa using hy
      rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
      all_goals
        first | exact (GeneralDeclarativeWitnessFullIntervals357.context_derives_ordinary_exact _ _ _ _ _).mp aa
              | exact (GeneralDeclarativeWitnessFullIntervals357.context_derives_ordinary_exact _ _ _ _ _).mp bb
              | exact (GeneralDeclarativeWitnessFullIntervals357.context_derives_ordinary_exact _ _ _ _ _).mp ab
              | exact (GeneralDeclarativeWitnessFullIntervals357.context_derives_ordinary_exact _ _ _ _ _).mp ba
  · intro h
    exact .invariantValue (.ordinary (h a (by simp) a (by simp))) (.ordinary (h b (by simp) b (by simp)))
      (.ordinary (h a (by simp) b (by simp))) (.ordinary (h b (by simp) a (by simp)))

theorem arguments_with_the_written_invariant_declaration_compare_exactly_slotwise554
    (reg : Registry) (m : Assignment) (context : Bool) (n : Nat)
    (a b : Fin n → OrdinaryWindow) :
    ContextDerivesArguments reg m context (invariantDeclaration554 n)
      (invariantArguments554 n a) (invariantArguments554 n b) ↔ ∀ k, pairCrossAt554 m (a k) (b k) := by
  induction n with
  | zero =>
    exact ⟨fun _ k => Fin.elim0 k,fun _ => .nil context⟩
  | succ n ih =>
    constructor
    · intro actual k
      cases actual with
      | cons first rest =>
        refine Fin.cases ?_ (fun j => ?_) k
        · exact (ordinary_invariant_argument_iff_pair_cross554 reg m _ _ _).mp first
        · exact (ih _ _).mp rest j
    · intro each
      have tail := (ih (fun k => a k.succ) (fun k => b k.succ)).mpr (fun k => each k.succ)
      exact .cons ((ordinary_invariant_argument_iff_pair_cross554 reg m _ _ _).mpr (each 0)) tail

theorem real_nominal_comparison_in_the_registered_ordinary_invariant_fragment_is_slotwise554
    {reg : Registry} {m : Assignment} {n name : Nat}
    (declared : reg[name]? = some (invariantDeclaration554 n))
    (a b : Fin n → OrdinaryWindow) :
    ContextDerives reg m false (invariantNominal554 name a) (invariantNominal554 name b) ↔
      ∀ k, pairCrossAt554 m (a k) (b k) := by
  constructor
  · intro actual
    cases actual with
    | nominal atName inside =>
      cases Option.some.inj (atName.symm.trans declared)
      exact (arguments_with_the_written_invariant_declaration_compare_exactly_slotwise554 reg m false n a b).mp inside
  · intro each
    exact .nominal declared ((arguments_with_the_written_invariant_declaration_compare_exactly_slotwise554
      reg m false n a b).mpr each)

end Yulang.I107FixedGoals550.NominalCentresSound554
