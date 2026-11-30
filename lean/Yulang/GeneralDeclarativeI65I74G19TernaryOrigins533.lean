import Yulang.GeneralDeclarativeI65I74G19CompilerOperands533
import Yulang.GeneralDeclarativeI65I74G19TernaryClass533
import Yulang.GeneralDeclarativeI65I74G19LexicalOrigin533

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedOutput439 (intCode tickCode)
open GeneralDeclarativeWitnessCompiler350
open GeneralDeclarativeWhereOutputBatch327 (direct_exact)
open CommonNominalFullCarrier (Equivalent)

def replayedOperands (b : Bool) : CompilerOperands533 (actualClass b) :=
  ⟨compileContext b,rfl,rfl,rfl,rfl,(prepared b).1,(prepared b).2,
    by cases b <;> rfl,rfl,by cases b <;> rfl,[leftFact,rightFact],
    (old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533 b).1,by
      intro r member
      change r ∈ (core b).current.ordinary.equations
      rw [(old_compiler_emits_both_written_conflicting_equations_and_keeps_empty_child533 b).2.2.2.2]
      exact List.mem_append_right [outerA,outerB,outerC] member⟩

def outputA (b : Bool) :
    Fin (originalKid533 (actualClass b).frame (firstAt b)).demand.outputs.length :=
  ⟨0,by cases b <;> decide +kernel⟩
def outputB (b : Bool) :
    Fin (originalKid533 (actualClass b).frame (nextAt b)).demand.outputs.length :=
  ⟨0,by cases b <;> decide +kernel⟩

def leftOrigin (b : Bool) : CompilerOperand533 (actualClass b) (replayedOperands b) (firstAt b) (outputA b) :=
  ⟨left,rfl,namedInt,rfl,(by intro h; have no := direct_exact.mpr h; cases no),intCode,by cases b <;> rfl⟩
def rightOrigin (b : Bool) : CompilerOperand533 (actualClass b) (replayedOperands b) (nextAt b) (outputB b) :=
  ⟨right,rfl,namedTick,rfl,(by intro h; have no := direct_exact.mpr h; cases no),tickCode,by cases b <;> rfl⟩

theorem physical_ternary_conflict_rederived_through_its_compiler_operand_ordinals533 (b : Bool) :
    ClassConflict533 (actualClass b) := by
  exact two_original_compiler_outputs_with_the_same_name_exclude_any_fitting_extension533
    (leftOrigin b) (rightOrigin b)
    (by cases b <;> simp [OriginalClass533.positions,actualClass])
    (by cases b <;> simp [OriginalClass533.positions,actualClass])
    (by cases b <;> rfl)
    (by intro m _; cases b <;> exact GeneralNominalCenteredHeadMatCompletionCollisionPackets.int_not_variant)

theorem all_nine_ternary_inputs_are_proved_from_their_actual_written_binders533 (b : Bool)
    (i : WhereAt533 (actualClass b).frame) : LexicallyGrounded533 (actualClass b) i := by
  intro j
  obtain ⟨ord,ordBound⟩ := i
  obtain ⟨arg,argBound⟩ := j
  have bound : ord < 3 := Nat.lt_of_lt_of_le ordBound (by cases b <;> decide +kernel)
  have casesOrd : ord = 0 ∨ ord = 1 ∨ ord = 2 := by omega
  rcases casesOrd with rfl|rfl|rfl
  all_goals
    have bound : arg < 3 := Nat.lt_of_lt_of_le argBound (by cases b <;> exact Nat.le_refl 3)
    have casesArg : arg = 0 ∨ arg = 1 ∨ arg = 2 := by omega
    rcases casesArg with rfl|rfl|rfl
  all_goals cases b
  all_goals
    first
    | exact ⟨left,.var 8,8,rfl,rfl,rfl,rfl⟩
    | exact ⟨left,.var 9,9,rfl,rfl,rfl,rfl⟩
    | exact ⟨left,.var 10,10,rfl,rfl,rfl,rfl⟩
    | exact ⟨right,.var 8,8,rfl,rfl,rfl,rfl⟩
    | exact ⟨right,.var 9,9,rfl,rfl,rfl,rfl⟩
    | exact ⟨right,.var 10,10,rfl,rfl,rfl,rfl⟩
    | exact ⟨empty,.var 8,8,rfl,rfl,rfl,rfl⟩
    | exact ⟨empty,.var 9,9,rfl,rfl,rfl,rfl⟩
    | exact ⟨empty,.var 10,10,rfl,rfl,rfl,rfl⟩

end Yulang.MergedChild533.TernaryLiteral
