import Yulang.GeneralDeclarativeI65I74G07CatalogueOccurrenceBound510
import Yulang.GeneralDeclarativeI65I74G07DerivedProposal510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

private theorem all_finite_children_can_supply_a_plan510
    (go : I72.Request → Option TreeCode509) (qs : List I72.Request)
    (all : ∀ q ∈ qs, ∃ w, go q = some w) :
    ∃ forest, planVisitForest510 go qs = some forest := by
  induction qs with
  | nil => exact ⟨.nil,rfl⟩
  | cons q qs ih =>
    obtain ⟨hq,checked⟩ := all q List.mem_cons_self
    obtain ⟨tail,ready⟩ := ih (fun child seen => all child (List.mem_cons_of_mem _ seen))
    exact ⟨.cons hq tail,by simp [planVisitForest510,checked,ready]⟩

theorem closed_actual_catalogue_supplies_all_visits_with_the_table_bound510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (root : I72.Request)
    (closed : SourceCatalogueClosed510 (locateUniquePinnedEvent510 rows) root)
    (q : I72.Request) (depth : Nat)
    (reach : ReachableSourceRequest510 (locateUniquePinnedEvent510 rows) root q)
    (enough : maxCatalogueOccurrence510 rows + 1 ≤ q.occurrence.length + depth) :
    ∃ w, planVisitTree510 (locateUniquePinnedEvent510 rows) depth q = some w := by
  induction depth generalizing q with
  | zero =>
    obtain ⟨i,e,h⟩ := closed q reach
    have len := unique_source_success_fixes_a_row_under_the_physical_occurrence_bound510 rows q i e h
    omega
  | succ n ih =>
    obtain ⟨i,e,h⟩ := closed q reach
    obtain ⟨forest,ready⟩ := all_finite_children_can_supply_a_plan510
      (planVisitTree510 (locateUniquePinnedEvent510 rows) n) e.1.kids (by
        intro child atEvent
        have len := every_original_where_edge_appends_one_occurrence_index510 e atEvent
        exact ih child (.child reach h atEvent) (by omega))
    exact ⟨.node i forest,by simp [planVisitTree510,h,ready]⟩

def tableVisitDepth510 {p : FullProblem} (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) : Nat :=
  maxCatalogueOccurrence510 rows + 1 - q.occurrence.length

def planAtTableBound510 {p : FullProblem} (rows : List (PhysicalPinnedSource510 p))
    (q : I72.Request) : Option TreeCode509 :=
  planVisitTree510 (locateUniquePinnedEvent510 rows) (tableVisitDepth510 rows q) q

theorem finite_table_planner_has_a_result_exactly_when_original_requests_are_closed510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (root : I72.Request) :
    (planAtTableBound510 rows root).isSome = true ↔
      SourceCatalogueClosed510 (locateUniquePinnedEvent510 rows) root := by
  constructor
  · intro has
    obtain ⟨w,planned⟩ := Option.isSome_iff_exists.mp has
    exact any_finite_successful_plan_requires_a_closed_source_catalogue510 (locateUniquePinnedEvent510 rows)
      root (tableVisitDepth510 rows root) w
      ((source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 ..).mp planned)
  · intro closed
    apply Option.isSome_iff_exists.mpr
    apply closed_actual_catalogue_supplies_all_visits_with_the_table_bound510 rows root closed _ _ .root
    unfold tableVisitDepth510
    omega

/-- Bound the scoped readback by the available actual source table only;
this is not a saturation or termination claim about the full compiler. -/
def deriveProposalAtTableBound510 {p : FullProblem} (s : SourceLedger502 p)
    (inputs : List (PhysicalPinnedSource510 p)) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (evidence : PreparedSelectedWire509) :=
  deriveOriginalProposal510 s inputs (tableVisitDepth510 inputs p.old.root) k lo hi u evidence

theorem proposal_at_derived_bound_preserves_the_postwrite_theorem510 {p : FullProblem}
    (s : SourceLedger502 p) (inputs : List (PhysicalPinnedSource510 p)) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (evidence : PreparedSelectedWire509)
    (a : DerivedOriginalProposal510 p) (made : deriveProposalAtTableBound510 s inputs k lo hi u evidence = some a) :
    SourceCatalogueClosed510 (locateUniquePinnedEvent510 inputs) p.old.root ∧
      a.rows.map decodeRowWrite509 = a.report.writes ∧
      ∀ m, FitsFull (appendExactRows509 p a.rows).state m →
        ExactResidualEvidence508 (appendExactRows509 p a.rows) (appendSourceLedger509 a.rows s) m
          (.selected k lo hi u a.report) := by
  have info := produced_proposal_has_the_same_original_tree_and_checked_old_wire510
    s inputs _ k lo hi u evidence a made
  exact ⟨any_finite_successful_plan_requires_a_closed_source_catalogue510
      (locateUniquePinnedEvent510 inputs) p.old.root _ a.visits info.1,
    a_derived_proposal_has_every_original_meaning_only_in_the_postwrite_snapshot510
      s inputs _ k lo hi u evidence a made⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
