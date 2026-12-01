import Yulang.GeneralDeclarativeI65I74I112RepairPositive571
import Yulang.GeneralDeclarativeI65I74G20G21Composition551

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.OldControl
open Yulang.I107FixedGoals550
open Checker408 (Problem Result)
open Positive
open OriginalHandoffFixture530 (sameNamedRules)
open GeneralDeclarativeI65 (State visible)
open GeneralDeclarationPatterns (Pattern)
open Yulang.G21OriginalKind535 (Site checkOriginalInt OriginalKindWire OriginalKindInput intArgument)

-- This reproduces the vulnerability of the old election boundary without
-- prescribing a purported complete boolean implementation of that boundary.
theorem old_selection_ignores_the_entire_write_tape (R : SourcePrimitives) (p : Problem)
    (r : Result) (i : Nat) (ws : List Check408.Write) :
    OldOriginalSelected R p {r with writes := ws} i ↔ OldOriginalSelected R p r i :=
  Iff.rfl

private theorem old_acceptance_ignores_writes (R : SourcePrimitives) (old : OldElectionBoundary R)
    (p : Problem) (r : Result) (i : Nat) (ws : List Check408.Write) :
    old.accepts p {r with writes := ws} i = old.accepts p r i := by
  cases h : old.accepts p r i with
  | true =>
    exact (old.exactSelection p {r with writes := ws} i).mpr ((old.exactSelection p r i).mp h)
  | false =>
    cases changed : old.accepts p {r with writes := ws} i with
    | false => rfl
    | true =>
      have same := (old.exactSelection p r i).mpr ((old.exactSelection p {r with writes := ws} i).mp changed)
      rw [h] at same
      cases same

open Yulang.I107FixedGoals550 (G20FiniteTreeTest551)

theorem whole_551_checks_are_oblivious_to_any_new_write_list (R : SourcePrimitives)
    (old : OldElectionBoundary R) (p : Problem) (r : Result) (i : Nat) (ws : List Check408.Write)
    (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply) (V : G21SlotSupply)
    (test : G20FiniteTreeTest551) (ordinary : List G20WindowCell) (kinds : List G21Cell) :
    checkG20Whole551 test R p {r with writes := ws} K U old i ordinary =
      checkG20Whole551 test R p r K U old i ordinary ∧
    checkG21Whole551 R p {r with writes := ws} K V old i kinds =
      checkG21Whole551 R p r K V old i kinds := by
  constructor
  · unfold checkG20Whole551
    rw [old_acceptance_ignores_writes R old p r i ws]
  · unfold checkG21Whole551
    rw [old_acceptance_ignores_writes R old p r i ws]

theorem actual_old_selection_accepts_the_original_and_all_three_result_substitutions :
    OldOriginalSelected sameNamedRules resultProblem (reportOf resultSource) 0 ∧
    OldOriginalSelected sameNamedRules resultProblem droppedWrites 0 ∧
    OldOriginalSelected sameNamedRules resultProblem reversedWrites 0 ∧
    OldOriginalSelected sameNamedRules resultProblem swappedVerdictChildren 0 := by
  let e := resultSource
  have mk : ∀ ds : List CommonRoleOutermostResolver.Dictionary,
      OldOriginalSelected sameNamedRules resultProblem
        { reportOf e with verdict := .selected (.node 218 ds) } 0 := by
    intro ds
    exact ⟨e.chosen.frame.decl,e.chosen,e.visibleAt,rfl,⟨e.trace⟩,ds,rfl⟩
  have selected : OldOriginalSelected sameNamedRules resultProblem (reportOf e) 0 :=
    mk [.node 57 [],.node 58 []]
  exact ⟨selected,selected,selected,mk [.node 58 [],.node 57 []]⟩

-- A control inside the OLD interface: it is permitted to select a test
-- keyed by the argument supplied by the caller after replacing the raw child.
def ignoredRigidSyntax (p : Pattern) : Pattern :=
  if p = .app 21 [] then .app 20 [] else p

def replacementSupply (U : G21SlotSupply) : G21SlotSupply where
  written s loc raw site a b w := U.written s loc (ignoredRigidSyntax raw) site a b w
  test s loc raw site a b w := U.test s loc (ignoredRigidSyntax raw) site a b w
  exact s loc raw site a b w := U.exact s loc (ignoredRigidSyntax raw) site a b w
  semantics s loc raw site a b w ok m fit := U.semantics s loc (ignoredRigidSyntax raw) site a b w ok m fit

open Yulang.I107FixedGoals550.MixedOriginal
open Yulang.G21OriginalKind535.Actual

def otherCandidateWire : OriginalKindWire := {rawLoc with candidateOrdinal := 1}

theorem both_visible_raw_children_are_read_distinctly_at_the_same_physical_argument :
    (Yulang.G21OriginalKind535.readOriginalKindInput authoredRowState q rawLoc).map (·.written) =
      some (.app 9 intChildren) ∧
    (Yulang.G21OriginalKind535.readOriginalKindInput authoredRowState q otherCandidateWire).map (·.written) =
      some (.app 9 boolChildren) := by
  decide +kernel

theorem old_slot_interface_checks_the_forged_child_if_the_supply_renames_it :
    checkOrderedDeclaredPosition21 authoredRowState scopedMixedPayloadSupply21
      9 boolChildren left right authoredMixedCell rawSite = false ∧
    checkOrderedDeclaredPosition21 authoredRowState (replacementSupply scopedMixedPayloadSupply21)
      9 boolChildren left right authoredMixedCell rawSite = true ∧
    checkOriginalInt authoredRowState q otherCandidateWire rawSite = false := by
  decide +kernel

def otherMixedRead : OriginalKindInput authoredRowState q otherCandidateWire :=
  (Yulang.G21OriginalKind535.readOriginalKindInput authoredRowState q otherCandidateWire).get
    (by decide +kernel)

theorem actual_other_written_child_with_the_same_int_endpoints_has_no_independent_lowering :
    ¬ Nonempty (OriginalChild authoredRowState q otherCandidateWire rawSite (.app 21 []) [1]) := by
  rintro ⟨o⟩
  have read := the_original_kind_receipt_is_unique_on_the_four_raw_ordinals o.input otherMixedRead
  have sourceApp : o.input.written = .app 9 boolChildren := by rw [read]; rfl
  have key := (Pattern.app.inj (o.written.symm.trans sourceApp)).1
  have lhs := o.leftAt
  rw [read,key] at lhs
  have sameLeft : o.left = intArgument :=
    (Option.some.inj (show some intArgument = some o.left from lhs)).symm
  have payload := o.payload
  rw [sameLeft] at payload
  change (∃ c : Inference.Base, some .bool = some c ∧ rawSite.parameter.kind = .value ∧
    some .int = some c ∧ Yulang.G21OriginalKind535.baseOf o.right = some c) ∨ False at payload
  rcases payload with ⟨c,boolKind,_,intKind,_⟩|empty
  · have bad := Option.some.inj (boolKind.trans intKind.symm)
    nomatch bad
  · exact empty

theorem apply_fixed_lowering_to_the_actually_written_other_candidate (target : OriginalRepairStage571) :
    ∃ lower : ChildCheck,
      lower authoredRowState q rawLoc rawSite (.app 20 []) [1] = true ∧
      lower authoredRowState q otherCandidateWire rawSite (.app 21 []) [1] = false := by
  obtain ⟨_,_,lower,reflects,_⟩ := target.2.2.2.2
  refine ⟨lower,(reflects _ _ _ _ _ _).mpr actual_mixed_raw_full_positive,?_⟩
  cases h : lower authoredRowState q otherCandidateWire rawSite (.app 21 []) [1] with
  | false => rfl
  | true =>
    exact (actual_other_written_child_with_the_same_int_endpoints_has_no_independent_lowering
      ((reflects _ _ _ _ _ _).mp h)).elim

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.OldControl
