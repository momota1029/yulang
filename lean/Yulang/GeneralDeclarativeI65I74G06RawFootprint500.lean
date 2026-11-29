import Yulang.GeneralDeclarativeI65I74G06SourceViewInvariance500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (State)
open GeneralDeclarativeDemand320 (Demand)
open GeneralDeclarativeWitnessOrigins350 (Table)
open OpenTail414
  (boundGenerators496 boundNames496 directedBoundGraph496 initialBounds496 aliasNames496
   initialProjectedAliases496 projectedAliasGraph496 checkProjectedConstructor496 allRawRows496
   rawAliasGraph496 rawStructuralPool496 initialRawStructuralGraph496 checkRawSiteCycle496
   checkRawDemandCycle496)

structure G06ObservedGraphsAgree500 (first last : GeneralDeclarativeHead320.State) : Prop where
  equations : first.equations = last.equations
  bounds : boundGenerators496 first = boundGenerators496 last

private theorem directed500 {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) : directedBoundGraph496 a = directedBoundGraph496 b := by
  simp only [directedBoundGraph496,boundNames496,initialBounds496,h.bounds]

private theorem projected500 {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) (t : Table) :
    projectedAliasGraph496 a t = projectedAliasGraph496 b t := by
  simp only [projectedAliasGraph496,aliasNames496,boundNames496,initialProjectedAliases496,
    directed500 h,h.bounds]

theorem g06_projected_lower_computation_reads_only_the_retained_graph_footprint500
    {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) (t : Table) (slot : Nat) :
    checkProjectedConstructor496 a t slot = checkProjectedConstructor496 b t slot := by
  simp only [checkProjectedConstructor496,projected500 h]

private theorem rawAlias500 {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) : rawAliasGraph496 a = rawAliasGraph496 b := by
  have table : allRawRows496 a = allRawRows496 b := by simp only [allRawRows496,h.equations]
  unfold rawAliasGraph496
  rw [table,projected500 h]

theorem g06_raw_site_test_reads_only_the_retained_graph_footprint500
    {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) (slot : Nat) :
    checkRawSiteCycle496 a slot = checkRawSiteCycle496 b slot := by
  simp only [checkRawSiteCycle496,initialRawStructuralGraph496,rawAlias500 h,rawStructuralPool496,
    h.equations]

theorem g06_raw_request_test_reads_only_the_retained_graph_footprint500
    {a b : GeneralDeclarativeHead320.State}
    (h : G06ObservedGraphsAgree500 a b) (q : Demand) :
    checkRawDemandCycle496 a q = checkRawDemandCycle496 b q := by
  simp only [checkRawDemandCycle496,g06_raw_site_test_reads_only_the_retained_graph_footprint500 h]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
