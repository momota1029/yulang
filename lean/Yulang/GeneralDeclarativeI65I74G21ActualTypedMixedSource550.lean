import Yulang.GeneralDeclarativeI65I74G21OriginalRowSlot550
import Yulang.GeneralDeclarativeI65I74G21Controls535

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
namespace Yulang.I107FixedGoals550
namespace MixedOriginal
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarationPatterns (Pattern)
open Yulang.G21OriginalKind535
open Yulang.G21OriginalKind535.Actual

def authoredRowState : State :=
  {s with current := {s.current with ordinary := {s.current.ordinary with normal :=
    {s.current.ordinary.normal with ordinary := [.rowLe (.var 5) (.var 7)]}}}}

def witnessModel : Model := {literalModel with assignment := fun n =>
  ((literalModel.assignment n).1,if n = 7 then effect else (literalModel.assignment n).2)}

theorem the_original_mixed_source_with_its_explicit_row_fact_has_a_fitting_model :
    Fits authoredRowState witnessModel := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,fitted_actual_originals_without_native_center535.1.2⟩
  · intro a ha
    change a ∈ [PresenceNormalForm.Atom.rowLe (.var 5) (.var 7)] at ha
    obtain rfl := List.mem_singleton.mp ha
    intro off has
    exact has
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

def authoredMixedCell : G21Cell :=
  ⟨⟨0,0,1,Fixture.complete⟩,[[6,0],[0],[0],[1]]⟩

def intChildren : List Pattern := [.var 6,.var 10,.var 11,.app 20 []]
def boolChildren : List Pattern := [.var 6,.var 10,.var 11,.app 21 []]

def checkFour21 (s : State) (children : List Pattern) (cell : G21Cell) : Bool :=
  cell.physical.kinds.all (checkOrderedDeclaredPosition21 s scopedMixedPayloadSupply21 9 children left right cell)

theorem the_written_mixed_positions_accept_an_actual_row_and_rigid_scalar_but_not_other_candidate_or_source :
    checkFour21 authoredRowState intChildren authoredMixedCell = true ∧
    checkFour21 authoredRowState boolChildren authoredMixedCell = false ∧
    checkFour21 s intChildren authoredMixedCell = false ∧
    checkFour21 authoredRowState intChildren
      {authoredMixedCell with payloads := [[10,0],[0],[0],[1]]} = false ∧
    checkFour21 authoredRowState intChildren {authoredMixedCell with payloads := [[1],[0],[0],[6,0]]} = false := by
  decide +kernel

theorem checked_raw_positions_identify_the_same_original_roster_not_a_new_election :
    (readOriginalKindInput authoredRowState q (authoredMixedCell.physical.wire 0)).map
      (fun a => (a.decl.id,a.input.lower,a.input.upper)) =
    (readOriginalKindInput s q ok).map (fun a => (a.decl.id,a.input.lower,a.input.upper)) := by decide +kernel

end MixedOriginal
end Yulang.I107FixedGoals550
