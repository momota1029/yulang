import Yulang.GeneralDeclarativeI65I74G11ActualRowValueSyntax525
import Yulang.GeneralDeclarativeI65I74MixedFixedCompanion442

set_option maxHeartbeats 62000000
set_option maxRecDepth 56000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open CommonNominalFullCarrier (Ty Equivalent nominal subtype_trans)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralDeclarativeHead320 (environment)
open ResidualScope508 (actualWriteEquation509)
open MixedFixed442 (two_kind_ref_equivalent_iff442)

def exactRowModel525 (e : Common.Row) : I72.Model :=
  ⟨fun n => (.base .str,if n = 12 then e else Common.rowEmpty),fun _ => none,fun _ => none⟩

theorem the_same_original_row_value_source_fits_with_any_effect_row_at_its_center525 (e : Common.Row) :
    I72.Fits (sourceExplicitProblem525 realRefFrame525).old.state (exactRowModel525 e) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩ <;> intro x absent <;> cases absent

def originalRowValueResult525 (e : Common.Row) : Ty := nominal 5 [.inr e,.inl (.base .str)]

theorem original_computed_heterogeneous_rhs_reads_the_actual_effect_center_in_the_same_model525
    (e : Common.Row) :
    actualWriteEquation509 (exactRowModel525 e) expectedRowValueWrite525 =
      some (85,originalRowValueResult525 e) := by
  rfl

def atLeastOneEffect525 : Common.Row := fun e => e = (27,[])

private theorem actual_nonempty_effect_differs525 : Common.rowEmpty ≠ atLeastOneEffect525 := by
  intro eq
  have present : atLeastOneEffect525 (27,[]) := rfl
  rw [←eq] at present
  exact present

/-- A previously absent atlas cannot be manufactured by projecting only
old value assignments. Even arbitrary ordinary Exprs lose this lane. -/
theorem no_value_only_ordinary_rhs_can_match_the_computed_row_value_output_for_all_the_actual_fits525 :
    ¬∃ rhs : Expr, ∀ e : Common.Row,
      Equivalent (value (environment (exactRowModel525 e).assignment) .actual rhs) (originalRowValueResult525 e) := by
  rintro ⟨rhs,equiv⟩
  have left := equiv Common.rowEmpty
  have right := equiv atLeastOneEffect525
  have same : value (environment (exactRowModel525 Common.rowEmpty).assignment) .actual rhs =
      value (environment (exactRowModel525 atLeastOneEffect525).assignment) .actual rhs := rfl
  rw [same] at left
  have a := subtype_trans left.2 right.1
  have b := subtype_trans right.2 left.1
  have different := (two_kind_ref_equivalent_iff442
    (k := 5) (l := 5) (a := Common.rowEmpty) (b := atLeastOneEffect525)
    (x := .base .str) (y := .base .str)).mp ⟨a,b⟩
  exact actual_nonempty_effect_differs525 different.2.1

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
