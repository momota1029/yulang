import Yulang.GeneralDeclarativeI65I74G07ProposalCatalogue509
import Yulang.GeneralDeclarativeI65I74G07CatalogueFixture509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem a_prewrite_proposal_can_be_replayed_as_the_same_report_after_its_writes509
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (v : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (ran : proposeFlatWrites509 s read k lo hi u r v = some rows) :
    ∃ catalogue : List (PhysicalEvent509 (appendExactRows509 p rows)), ∃ w,
      checkFlatRetained509 (appendSourceLedger509 rows s) (readOriginalEventTable509 catalogue)
        (.inr (.selected k lo hi u r)) (.inr w) = true := by
  obtain ⟨d,t,a,_,same,proposal,rfl⟩ :=
    (old_nat_fields_can_exactly_propose_unretained_original_writes509 s read k lo hi u r rows).mp ⟨v,ran⟩
  let rows := originalTreeRows509 t
  let moved := moveSelectedTree509 rows t
  let catalogue := originalEventPreorder509 moved
  refine ⟨catalogue,?_⟩
  apply (exact_three_nat_lists_suffice_for_every_catalogued_retained_report509
    (appendSourceLedger509 rows s) (readOriginalEventTable509 catalogue) (.selected k lo hi u r)).mpr
  have correct := expecting_the_same_prepared_proposal_after_its_exact_writes509 s a t k lo hi u r
  dsimp only at correct
  exact ⟨d,moved,appendValueSite509 rows a,
    a_tree_listed_in_the_physical_table_is_addressed509 moved catalogue (fun _ found => found),
    (moved_tree_does_not_change_the_original_selected_frame509 rows t).trans same,correct.mpr proposal⟩

theorem the_same_exact_retained_rows_do_not_restrict_models_twice509
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) (m : I72.Model) :
    FitsFull (appendExactRows509 (appendExactRows509 p rows) rows).state m ↔
    FitsFull (appendExactRows509 p rows).state m := by
  constructor
  · intro twice
    exact ((appending_original_target_rows_keeps_all_old_constraints509 (appendExactRows509 p rows) rows m).mp twice).1
  · intro first
    refine (appending_original_target_rows_keeps_all_old_constraints509
      (appendExactRows509 p rows) rows m).mpr ⟨first,?_⟩
    exact ((appending_original_target_rows_keeps_all_old_constraints509 p rows m).mp first).2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
