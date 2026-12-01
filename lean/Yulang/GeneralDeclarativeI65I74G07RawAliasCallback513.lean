import Yulang.GeneralDeclarativeI65I74G07ExactRawAliasRepresentatives513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeDemand320 (Demand)
open OpenTail414 (rawStructuralPool496 rawShapeChildren496 initialRawStructuralGraph496
  rawAliasGraph496 checkRawSiteCycle496 checkRawDemandCycle496)
open OpenTail414.FiniteClosure496 (Graph run lookup)

def originalSiteWithAliasGraph513 (s : Raw511) (alias : Graph) (site : Nat) : Bool :=
  let points := rawStructuralPool496 s site
  let reach := materializeClosedPairs512 points fun a b =>
    points.contains a && s.equations.any
      (fun row => alias a row.left && (rawShapeChildren496 row).contains b)
  points.any fun stop => lookup reach site stop && alias stop site

theorem the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513
    (s : Raw511) (alias : Graph) (exactRelation : alias = rawAliasGraph496 s) (site : Nat) :
    originalSiteWithAliasGraph513 s alias site = checkRawSiteCycle496 s site := by
  subst alias
  rfl

def originalSiteWithRepresentativeTable513 (s : Raw511) (t : RawAliasRepresentativeTable513) (site : Nat) : Bool :=
  originalSiteWithAliasGraph513 s (rawAliasRepresentativeBit513 t) site

theorem the_representative_table_accepts_exactly_the_same_old_raw_site_cycle_bit513
    (s : Raw511) (site : Nat) :
    originalSiteWithRepresentativeTable513 s (materializedRawAliasRepresentativeTable513 s) site =
      checkRawSiteCycle496 s site :=
  the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513 _ _
    (the_linear_representative_table_reads_exactly_the_old_original_raw_aliases513 s) site

def originalDemandThroughSiteRead513 (read : Nat → Bool) (d : Demand) : Bool :=
  d.arguments.any fun a => read a.lower

theorem any_pointwise_exact_site_read_gives_the_same_complete_raw_demand_bit513
    (s : Raw511) (read : Nat → Bool) (same : ∀ site, read site = checkRawSiteCycle496 s site) (d : Demand) :
    originalDemandThroughSiteRead513 read d = checkRawDemandCycle496 s d := by
  have readEq : read = checkRawSiteCycle496 s := funext same
  subst read
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
