import Yulang.GeneralDeclarativeI65I74G07ReassembleChosenAnchor517

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply507)

/-- I-104 deadline remainder for this executable G07 route. The compiler's
actual chosen positive head and original finite body are needed at the same
request and slot. No rival tape, elaborated output, or postwrite model is
required as input. One source per original problem and ledger must cover one
representative for each exact report. This does not assert necessity for
another checker. -/
def G07OriginalSplitSourceProducer517 : Prop :=
  SourceSupply507 → ∀ (p : FullProblem) (s : SourceLedger502 p),
    ∃ source : SeparateChosenInputs517 p,
      ∀ k lo hi uKey r, ExactResidualReport508 p s (.selected k lo hi uKey r) →
        ∃ a : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
          ∀ row ∈ originalEventPreorder509 a.tree, ReadsChosenPhysicalSlot517 source row

theorem closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517
    (provide : G07OriginalSplitSourceProducer517) : G07Goal515 := by
  apply the_frozen_postwrite_goal_follows_if_the_actual_source_supplies_report_coverage516
  intro supply p
  have get : ∀ s : SourceLedger502 p, ∃ read : ReadActualEvents509 p,
      CoversOriginalSelectedReports516 s read := by
    intro s
    obtain ⟨source,exactness⟩ := provide supply p s
    refine ⟨readFromSeparateInputs517 source.asSplit,
      coverage_of_one_finite_original_anchor_per_report_suffices516 s _ ?_⟩
    intro k lo hi uKey r before
    obtain ⟨a,listed⟩ := exactness k lo hi uKey r before
    obtain ⟨b,_,_,sourced⟩ := rebuilt_rosters_keep_the_exact_whole_report_and_match_the_split_cell_reader517
      a source listed
    exact ⟨b,fun row hit _ => sourced row hit⟩
  exact Classical.skolem.mp get

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
