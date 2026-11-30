import Yulang.GeneralDeclarativeI65I74G21RigidLocatorFixture536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions Place findPosition oldPosition found_position_is_literal)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (Slot)

def literalScalar536 (base : Inference.Base) : Expr := .primitive (.scalar base) []

/-- Read one already-written direct scalar in an actual raw equation.
The new route is local: it does not reify other positions, create graph
vertices, or conclude that a matching scalar is safe in the quotient. -/
def readExistingInlineRigid536 (s : State) (q : Request) (w : OriginalKindWire) (tape : List Site)
    {n : Nat} (pos : Positions n) (root : Fin n) (i : Nat) : Option (Inference.Base × Fin n) := do
  let f ← readFlatNativeFrontier536 s q w tape pos root
  let (base,raw) ← selectedRigidChild536 f i
  let ord := (pos.cells.get root).oldOrdinal
  let row ← s.current.ordinary.equations[ord]?
  if eqExpr row.right (.nominal f.key f.actual) && eqExpr raw (literalScalar536 base) then
    let found ← findPosition pos (.rowPos ord [.argument i])
    pure (base,found)
  else none

def ExactExistingInlineRigid536 (s : State) (q : Request) (w : OriginalKindWire) (tape : List Site)
    {n : Nat} (pos : Positions n) (root : Fin n) (i : Nat) (base : Inference.Base) (target : Fin n) : Prop :=
  let ord := (pos.cells.get root).oldOrdinal
  ∃ f : NativeFrontier536, ∃ row : Equation,
    readFlatNativeFrontier536 s q w tape pos root = some f ∧
    f.projected[i]? = some (literalScalar536 base) ∧
    f.actual[i]? = some (literalScalar536 base) ∧
    s.current.ordinary.equations[ord]? = some row ∧ row.right = .nominal f.key f.actual ∧
    findPosition pos (.rowPos ord [.argument i]) = some target

theorem existing_inline_scalar_replay_is_exact_at_the_real_raw_equation_and_path536
    {s q w tape} {n : Nat} {pos : Positions n} {root target : Fin n} {i base} :
    readExistingInlineRigid536 s q w tape pos root i = some (base,target) ↔
      ExactExistingInlineRigid536 s q w tape pos root i base target := by
  constructor
  · intro yes
    obtain ⟨f,frontier,tailRead⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨⟨tag,raw⟩,selected,remaining⟩ := Option.bind_eq_some_iff.mp tailRead
    obtain ⟨row,atRow,check⟩ := Option.bind_eq_some_iff.mp remaining
    change (if (eqExpr row.right (.nominal f.key f.actual) && eqExpr raw (literalScalar536 tag)) = true then
      (findPosition pos (.rowPos (pos.cells.get root).oldOrdinal [.argument i])).bind
        (fun j => some (tag,j)) else none) = some (base,target) at check
    split at check
    · rename_i tests
      obtain ⟨found,where_,taken⟩ := Option.bind_eq_some_iff.mp check
      cases Option.some.inj taken
      have passed := Bool.and_eq_true_iff.mp tests
      have form := (eq_expr ..).mp passed.1
      have actual := (eq_expr ..).mp passed.2
      have strict := selected_flat_rigid_child_is_exactly_the_same_original_slot536.mp selected
      exact ⟨f,row,frontier,strict.1,strict.2.trans (congrArg some actual),atRow,form,where_⟩
    · cases check
  · rintro ⟨f,row,frontier,query,raw,atRow,same,coord⟩
    have selected := selected_flat_rigid_child_is_exactly_the_same_original_slot536.mpr ⟨query,raw⟩
    have parent := (eq_expr ..).mpr same
    have leaf := (eq_expr (literalScalar536 base) (literalScalar536 base)).mpr rfl
    simp [readExistingInlineRigid536,frontier,selected,atRow,parent,leaf,coord]

theorem replayed_inline_rigid_leaf_stays_at_its_authored_raw_row_and_operand536
    {s q w tape} {n : Nat} {pos : Positions n} {root target : Fin n} {i base}
    (yes : readExistingInlineRigid536 s q w tape pos root i = some (base,target)) :
    oldPosition pos target = .rowPos (pos.cells.get root).oldOrdinal [.argument i] := by
  obtain ⟨_,_,_,_,_,_,_,exact⟩ := existing_inline_scalar_replay_is_exact_at_the_real_raw_equation_and_path536.mp yes
  exact found_position_is_literal exact

namespace Actual
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem new_narrow_inline_scalar_reader_can_read_the_authored_source_where_legacy_descent_cannot536 :
    readExistingInlineRigid536 inlineState536 q ok Fixture.complete inlinePositions536 0 3 = some (.int,1) ∧
    GeneralDeclarativeI65.I72.ObservationAlternatives473.readTermAt inlineState536 inlinePositions536 1 = none ∧
    readExistingInlineRigid536 rawProjectionState q ok Fixture.complete namedPositions536 0 3 = none := by
  decide +kernel

def wrongScalarState536 := replaceOrdinary536 rawProjectionState
  { rawProjectionState.current.ordinary with equations :=
      [⟨1,.nominal 9 [.variable 5,.variable 11,.variable 12,literalScalar536 .bool]⟩,rawLeaf] }

theorem actual_raw_inline_bool_is_not_receipted_under_the_int_query536 :
    readRigidChildLocation536 wrongScalarState536 q ok Fixture.complete inlinePositions536 0 3 = some (.int,1) ∧
    readExistingInlineRigid536 wrongScalarState536 q ok Fixture.complete inlinePositions536 0 3 = none ∧
    readExistingInlineRigid536 inlineState536 q ok Fixture.complete inlinePositions536 0 2 = none := by
  decide +kernel
end Actual
end Yulang.G21OriginalKind535
