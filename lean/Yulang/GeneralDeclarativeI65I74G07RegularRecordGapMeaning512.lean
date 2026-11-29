import Yulang.GeneralDeclarativeI65I74G07RegularRecordRankGap512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeHead320 (Models Equation)
open GeneralDeclarativeBounds319 (Bound bound_sound)
open GeneralDeclarativeGraphRows321 (structural literal_head)
open GeneralDeclarativeK2Graph321 (Descends)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Subtype Equivalent record subtype_trans)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans record_congr)
open CommonNominalFullDemand (Environment AcceptAt)

theorem the_fitted_regular_record_fixture_has_an_actual_written_record_to_child_edge512 :
    Descends (structural actualRegularRecordGap512) 0 1 := by
  exact ⟨.record [(8,1)],literal_head
    (exp:=.record 8 (.variable 1) (.primitive .emptyRecord []))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl,
    List.mem_cons_self⟩

theorem the_fitted_recursive_record_carrier_is_not_a_bottom_fallback512 (label : Nat) :
    ¬ Subtype (regularRecordType512 label) .bottom := by
  intro le
  let e : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have ok : AcceptAt Common.rowLe 0 e .bottom (.atom (.base .int)) := by
    intro o _
    cases o <;> trivial
  have impossible := le 0 0 e (.atom (.base .int)) ok (.base .int) rfl
  change False at impossible
  exact impossible

theorem every_ordinary_fit_of_this_genuine_gap_identifies_the_root_and_its_written_child512
    (m : Assignment) (fit : Models actualRegularRecordGap512 m) :
    Equivalent (m 0).1 (m 1).1 := by
  have b1 : Subtype (m 0).1 (m 1).1 := bound_sound m fit.1 (.interval List.mem_cons_self)
  have b2 : Subtype (m 2).1 (m 3).1 :=
    bound_sound m fit.1 (.interval (List.mem_cons_of_mem _ List.mem_cons_self))
  have same12 : Equivalent (m 1).1 (m 2).1 :=
    fit.2 (⟨1,.variable 2⟩ : Equation) List.mem_cons_self
  have same30 : Equivalent (m 3).1 (m 0).1 :=
    fit.2 (⟨3,.variable 0⟩ : Equation) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨b1,subtype_trans same12.1 (subtype_trans b2 same30.1)⟩

theorem every_fit_solves_a_real_recursive_record_equation_not_a_numeric_rank_equation512
    (m : Assignment) (fit : Models actualRegularRecordGap512 m) :
    Equivalent (m 0).1 (record 8 (m 0).1 .emptyRecord) := by
  have exactRow : Equivalent (m 0).1 (record 8 (m 1).1 .emptyRecord) :=
    fit.2 (⟨0,.record 8 (.variable 1) (.primitive .emptyRecord [])⟩ : Equation)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have same := every_ordinary_fit_of_this_genuine_gap_identifies_the_root_and_its_written_child512 m fit
  exact eqv_trans exactRow (record_congr 8 ⟨same.2,same.1⟩ (eqv_refl _))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
