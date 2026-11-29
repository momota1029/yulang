import Yulang.GeneralDeclarativeI65I74G07DirectedWorklistFootprint514

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeHead320 (Equation Models)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Ty record subtype_refl)
open OpenTail414 (rawShapeChildren496 rawStructuralPool496 initialRawStructuralGraph496
  rawAliasGraph496 raw_alias_graph_exact496 raw_structural_graph_contained496 checkRawSiteCycle496)
open OpenTail414.FiniteClosure496 (Graph Walk run run_exact)

def oneNestedStructuralRow514 (i : Nat) : Equation :=
  ⟨i+1,.record 8 (.variable i) (.primitive .emptyRecord [])⟩

def typedNestedStructuralRows514 (n : Nat) : Raw511 :=
  ⟨⟨[],[]⟩,⟨0,.primitive .emptyRecord []⟩ :: (List.range n).map oneNestedStructuralRow514⟩

def exactNestedRecordValue514 : Nat → Ty
  | 0 => .emptyRecord
  | i+1 => record 8 (exactNestedRecordValue514 i) .emptyRecord

def typedNestedStructuralAssignment514 : Assignment :=
  fun n => (exactNestedRecordValue514 n,Common.rowEmpty)

theorem every_depth_of_the_written_nested_record_has_an_ordinary_model514 (n : Nat) :
    Models (typedNestedStructuralRows514 n) typedNestedStructuralAssignment514 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a impossible
    cases impossible
  · intro a impossible
    cases impossible
  · intro row used
    change row ∈ ⟨0,.primitive .emptyRecord []⟩ :: (List.range n).map oneNestedStructuralRow514 at used
    rcases List.mem_cons.mp used with rfl|built
    · exact ⟨subtype_refl _,subtype_refl _⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp built
    exact ⟨subtype_refl _,subtype_refl _⟩

private theorem nested_bound_is_refl514 (n : Nat) {a b : Nat}
    (has : Bound (typedNestedStructuralRows514 n).normal a b) : a = b := by
  induction has with
  | interval seen => cases seen
  | constraint seen => cases seen
  | refl _ => rfl
  | trans _ _ first last => exact first.trans last

private theorem no_variable_equation_in_the_nested_structure514 (n a b : Nat) :
    (⟨a,.variable b⟩ : Equation) ∉ (typedNestedStructuralRows514 n).equations := by
  intro hit
  rcases List.mem_cons.mp hit with impossible|tail
  · cases impossible
  · obtain ⟨i,_,impossible⟩ := List.mem_map.mp tail
    cases impossible

theorem the_typed_nested_record_raw_alias_is_only_true_identity514 (n a b : Nat) :
    rawAliasGraph496 (typedNestedStructuralRows514 n) a b = true ↔ a = b := by
  rw [raw_alias_graph_exact496]
  constructor
  · intro eq
    induction eq with
    | bounds p _ => exact nested_bound_is_refl514 n p
    | forward written => exact False.elim (no_variable_equation_in_the_nested_structure514 _ _ _ written)
    | backward written => exact False.elim (no_variable_equation_in_the_nested_structure514 _ _ _ written)
    | trans _ _ first last => exact first.trans last
  · rintro rfl
    exact GeneralDeclarativeLowerKnown321.alias_refl _

theorem every_real_nested_child_is_a_strictly_smaller_level514
    (n site a b : Nat) (edge : initialRawStructuralGraph496 (typedNestedStructuralRows514 n) site a b = true) :
    b < a := by
  simp only [initialRawStructuralGraph496,Bool.and_eq_true,List.any_eq_true,
    the_typed_nested_record_raw_alias_is_only_true_identity514,List.contains_iff_mem] at edge
  obtain ⟨_,row,hit,rfl,desc⟩ := edge
  rcases List.mem_cons.mp hit with rfl|written
  · cases desc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp written
  change b ∈ [i] at desc
  have eqB : b = i := List.mem_singleton.mp desc
  subst b
  exact Nat.lt_succ_self _

private theorem nested_height_appears_in_original_shape_pool514 {n a : Nat} (inside : a ≤ n) :
    a ∈ rawStructuralPool496 (typedNestedStructuralRows514 n) n := by
  by_cases top : a = n
  · subst a
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨oneNestedStructuralRow514 a, List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨a,List.mem_range.mpr (by omega),rfl⟩),?_⟩
    exact List.mem_cons_self

theorem all_smaller_nested_levels_are_reached_through_actual_literal_children514
    (n a b : Nat) (within : a ≤ n) (below : b < a) :
    Walk (initialRawStructuralGraph496 (typedNestedStructuralRows514 n) n) a b := by
  induction a with
  | zero => omega
  | succ x ih =>
    have link : initialRawStructuralGraph496 (typedNestedStructuralRows514 n) n (x+1) x = true := by
      simp only [initialRawStructuralGraph496,Bool.and_eq_true,List.any_eq_true,
        the_typed_nested_record_raw_alias_is_only_true_identity514,List.contains_iff_mem]
      exact ⟨nested_height_appears_in_original_shape_pool514 within,oneNestedStructuralRow514 x,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),rfl⟩),rfl,List.mem_cons_self⟩
    by_cases atNext : b = x
    · subst b
      exact .step link
    · exact .along (.step link) (ih (by omega) (by omega))

theorem nested_shape_root_does_not_gain_a_false_raw_cycle_in_either_reader514 (n : Nat) :
    originalRawStructuralWorklistBit514 (typedNestedStructuralRows514 n)
      (rawAliasGraph496 (typedNestedStructuralRows514 n)) n = false ∧
    checkRawSiteCycle496 (typedNestedStructuralRows514 n) n = false := by
  rw [raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 _ _ rfl n]
  suffices h : checkRawSiteCycle496 (typedNestedStructuralRows514 n) n = false from ⟨h,h⟩
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [checkRawSiteCycle496,List.any_eq_true,Bool.and_eq_true,
    run_exact (raw_structural_graph_contained496 (typedNestedStructuralRows514 n) n),
    the_typed_nested_record_raw_alias_is_only_true_identity514] at h
  obtain ⟨b,_,walk,eq⟩ := h
  have falling {x y : Nat}
      (w : Walk (initialRawStructuralGraph496 (typedNestedStructuralRows514 n) n) x y) :
      y < x := by
    induction w with
    | step seen => exact every_real_nested_child_is_a_strictly_smaller_level514 _ _ _ _ seen
    | along _ _ first last => exact Nat.lt_trans last first
  have strict := falling walk
  omega

def rawRegularCycleWithActualModel514 : Raw511 :=
  {actualRegularRecordGap512 with normal :=
    {actualRegularRecordGap512.normal with intervals := actualRegularRecordGap512.normal.intervals ++ [(1,0)]}}

theorem adding_the_actual_reverse_interval_creates_a_true_raw_cycle_without_destroying_the_regular_model514 :
    Models rawRegularCycleWithActualModel514 actualRegularRecordAssignment512 ∧
    originalRawStructuralWorklistBit514 rawRegularCycleWithActualModel514
      (rawAliasGraph496 rawRegularCycleWithActualModel514) 0 = true := by
  refine ⟨⟨⟨the_genuine_record_rank_gap_has_an_ordinary_model_without_any_malformed_value512.1.1,
    fun _ _ => subtype_refl _⟩,the_genuine_record_rank_gap_has_an_ordinary_model_without_any_malformed_value512.2⟩,?_⟩
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
