import Yulang.GeneralDeclarativeI65I74MaskWhereVisibility495
import Yulang.GeneralDeclarativeI65I74OriginalMaskTripletExamplesFixture498

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table)

def replaceAliasWithSource495 : Table :=
  let base := tripletAliasTable495 99 []
  {base with authored := lowerViaOutputAlias495 :: base.authored}

def releaseUnrelatedInteger495 : Table :=
  let base := tripletAliasTable495 99 []
  {base with produced := base.produced ++ [(intRow 1,890)], released := [890]}

theorem original_where_provenance_footprint_is_the_listed_four_rows495 :
    originalMaskTripletRows495 spanClaim494 (tripletAliasReceipt495 99) =
      [lowerOrdinaryValue495 99,lowerViaOutputAlias495,realCenterTail494,realUpperTail494] :=
  rfl

theorem unrelated_release_cannot_fill_the_actual_lower_alias_row495 :
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      releaseUnrelatedInteger495 (tripletAliasReceipt495 99) = false := by
  decide +kernel

theorem independently_authored_route_can_supply_the_same_alias495 :
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      replaceAliasWithSource495 (tripletAliasReceipt495 99) = true ∧
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      replaceAliasWithSource495 (tripletAliasReceipt495 99) =
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 [77]) (tripletAliasReceipt495 99) := by
  decide +kernel

def newlyCyclicTripletRows495 : GeneralDeclarativeHead320.State :=
  let s := tripletAliasRows495 99
  {s with equations := s.equations ++ [⟨0,.variant 55 (.variable 0)⟩]}

theorem additive_shape_check_does_not_hide_the_original_root_cycle495 :
    !(checkOriginalMaskTriplet495
      (RetainedFull445.liftProblem ((spanBuild494 newlyCyclicTripletRows495).get rfl))
      spanClaim494 spanMenuClaim494 (tripletAliasTable495 99 [77]) (tripletAliasReceipt495 99)) = true := by
  decide +kernel

theorem same_added_self_edge_really_is_a_raw_K2_cycle495 :
    GeneralDeclarativeK2Alias321.AliasCycle newlyCyclicTripletRows495
      (GeneralDeclarativeGraphRows321.observed newlyCyclicTripletRows495) 0 := by
  refine ⟨0,0,⟨.variant 55 0,GeneralDeclarativeGraphRows321.literal_head
    (exp := .variant 55 (.variable 0)) ?_ rfl,?_⟩,.refl _,GeneralDeclarativeLowerKnown321.alias_refl _⟩
  · decide +kernel
  · simp [GeneralDeclarativeK2Graph321.Shape.children]

#print axioms backed_alias_path_keeps_exact_indices_on_its_visibility_footprint495
#print axioms linked_width_read_keeps_its_original_value_rows495
#print axioms original_triplet_acceptance_is_monotone_on_its_own_rows495
#print axioms the_original_mask_triplet_ignores_all_off_footprint_changes495
#print axioms original_where_provenance_footprint_is_the_listed_four_rows495
#print axioms unrelated_release_cannot_fill_the_actual_lower_alias_row495
#print axioms independently_authored_route_can_supply_the_same_alias495
#print axioms additive_shape_check_does_not_hide_the_original_root_cycle495
#print axioms same_added_self_edge_really_is_a_raw_K2_cycle495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
