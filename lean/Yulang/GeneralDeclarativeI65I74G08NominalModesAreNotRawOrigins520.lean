import Yulang.GeneralDeclarativeI65I74G08ActualApprovedNominalBody520
import Yulang.GeneralDeclarativeI65I74G08OpenArgumentStart519

set_option maxHeartbeats 42000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508.AuthoredJoinFixture510
open RetainedFull445 (FullProblem liftProblem)
open RoutedNominalPoint456 (cov)
open PreparedDeclarations463 (readOriginalHead)
open GeneralDeclarativeHead320 (Equation)
open ObservationAlternatives473 (Positions oldPosition readTermAt)
open ObservationRawAlias471
open CandidateTape485

/-- Diagnostic contrast, not a new default or a fabricated ordinary
root. Add precisely the mode of the existing written nominal proof;
keep every old ordinary equation and source origin unchanged. -/
def contrastedNominalModesCore520 : GeneralDeclarativeI65.State :=
  {actualJoinCore510 with modes := List.replicate 20 [] ++ [[cov]]}

def contrastedNominalModeProblem520 : FullProblem :=
  liftProblem ⟨⟨contrastedNominalModesCore520,⟨fun _ _ _ _ => none⟩⟩,actualJoinRequest510⟩

theorem adding_the_existing_nominal_mode_repairs_only_the_query_not_the_ordinary_source520 :
    (readOriginalHead contrastedNominalModeProblem520.old ⟨0,0⟩).map
      (fun h => (h.capture.lower,h.capture.center,h.capture.upper)) = some (20,20,20) ∧
    contrastedNominalModesCore520.current.ordinary.equations.map Equation.left = [10,60] := by
  decide +kernel

def originalNominalSourceCut520 : List410.ExactEscapeWire :=
  ⟨(List.range 70).map (fun i => if i = 20 then 1 else 0),[0,1]⟩

private theorem no_raw_write_name_is_aliased_to_the_approved_nominal_demand520
    (row : Equation) (old : row ∈ contrastedNominalModesCore520.current.ordinary.equations) :
    ¬ GeneralDeclarativeLowerKnown321.Alias contrastedNominalModesCore520.current.ordinary 20 row.left := by
  have named : row.left ∈ [10,60] := by
    rw [← adding_the_existing_nominal_mode_repairs_only_the_query_not_the_ordinary_source520.2]
    exact List.mem_map.mpr ⟨row,old,rfl⟩
  apply raw_no_alias_iff_finite_side_cut.mp
  refine ⟨originalNominalSourceCut520,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  rcases named with n|n <;> rw [n] <;> decide +kernel

theorem even_with_the_matching_nominal_mode_no_position_table_can_invent_a_raw_logical_source_at_twenty520
    {n : Nat} (pos : Positions n) (i : Fin n) (tag : oldPosition pos i = .logical 20) :
    readTermAt contrastedNominalModesCore520 pos i = none := by
  cases checked : readTermAt contrastedNominalModesCore520 pos i with
  | none => rfl
  | some term =>
    unfold oldPosition at tag
    unfold readTermAt at checked
    obtain ⟨row,source,ran⟩ := Option.bind_eq_some_iff.mp checked
    dsimp only at ran
    have reduced :
        (if checkWholeClass contrastedNominalModesCore520.current.ordinary 20 (pos.classes.get i) &&
          decide (row.left ∈ connectedKeys (pos.classes.get i)) &&
          ObservationSyntax471.isDefinedAt row.left row then some row.right else none) = some term := by
      simpa only [tag] using ran
    split at reduced
    · rename_i proved
      obtain ⟨⟨cert,linked⟩,_⟩ := Bool.and_eq_true_iff.mp proved |>.imp Bool.and_eq_true_iff.mp id
      have connection := (checked_class_is_exact_for_every_name cert _).mp (of_decide_eq_true linked)
      exact False.elim (no_raw_write_name_is_aliased_to_the_approved_nominal_demand520 row
        (List.mem_of_getElem? source) connection)
    · cases reduced

theorem adding_mode_authority_alone_cannot_make_the_approved_nominal_open_start_succeed520
    {n : Nat} (gd : PreparedDeclarations463.CheckedTable contrastedNominalModeProblem520.old.state.core.current)
    (pos : Positions n) (coordinate : Fin n) :
    readOriginalOpenStart519 contrastedNominalModeProblem520 gd pos 0 0 coordinate = none := by
  cases run : readOriginalOpenStart519 contrastedNominalModeProblem520 gd pos 0 0 coordinate with
  | none => rfl
  | some actual =>
    have index : actual.head.location.headArgument = 0 :=
      congrArg PreparedDeclarations463.HeadAddress.headArgument actual.address
    have reads := actual.head.actualArgument
    rw [index] at reads
    have capture : actual.head.capture = ⟨20,20,20⟩ :=
      Option.some.inj reads.symm
    have anchor := actual.root
    rw [capture] at anchor
    have absent := even_with_the_matching_nominal_mode_no_position_table_can_invent_a_raw_logical_source_at_twenty520
      pos coordinate anchor
    have impossible := absent.symm.trans actual.exactTerm
    cases impossible

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
