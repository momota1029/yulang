import Yulang.GeneralDeclarativeI65I74G07MaterializedRankPairs512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeDemand320 (Demand)
open OpenTail414 (allRawRows496 visibleVariablePairs496 aliasNames496 boundNames496 initialBounds496
  rawShapeChildren496 rawStructuralPool496 rawAliasGraph496 checkRawSiteCycle496 checkRawDemandCycle496)
open OpenTail414.FiniteClosure496 (lookup)

def materializedOriginalRawAliasPairs512 (s : Raw511) : List (Nat × Nat) :=
  let d := materializeClosedPairs512 (boundNames496 s) (initialBounds496 s)
  let t := allRawRows496 s
  let vars := visibleVariablePairs496 t
  materializeClosedPairs512 (aliasNames496 s t) fun a b =>
    (lookup d a b && lookup d b a) || (vars.contains (a,b) || vars.contains (b,a))

def readOriginalRawAliases512 (pairs : List (Nat × Nat)) (a b : Nat) : Bool :=
  decide (a = b) || lookup pairs a b

theorem materialized_original_raw_aliases_are_not_the_mixed_aliases_but_the_old_raw_view512
    (s : Raw511) :
    readOriginalRawAliases512 (materializedOriginalRawAliasPairs512 s) = rawAliasGraph496 s := rfl

def materializedOriginalRawSiteBitOn512 (s : Raw511) (data : List (Nat × Nat)) (site : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let alias := readOriginalRawAliases512 data
  let trace := materializeClosedPairs512 pool fun a b =>
    pool.contains a &&
      s.equations.any (fun row => alias a row.left && (rawShapeChildren496 row).contains b)
  pool.any (fun last => lookup trace site last && alias last site)

theorem original_raw_site_check_is_exact_even_through_explicit_pair_data512 (s : Raw511) (site : Nat) :
    materializedOriginalRawSiteBitOn512 s (materializedOriginalRawAliasPairs512 s) site =
      checkRawSiteCycle496 s site := rfl

def materializedOriginalRawDemandOn512 (s : Raw511) (data : List (Nat × Nat)) (d : Demand) : Bool :=
  d.arguments.any fun a => materializedOriginalRawSiteBitOn512 s data a.lower

theorem materialized_original_raw_demand_keeps_the_existing_priority_for_every_request512
    (s : Raw511) (d : Demand) :
    materializedOriginalRawDemandOn512 s (materializedOriginalRawAliasPairs512 s) d =
      checkRawDemandCycle496 s d := by
  simp only [materializedOriginalRawDemandOn512,checkRawDemandCycle496,
    original_raw_site_check_is_exact_even_through_explicit_pair_data512]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
