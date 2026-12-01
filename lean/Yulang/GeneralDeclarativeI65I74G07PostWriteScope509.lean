import Yulang.GeneralDeclarativeI65I74G07TransportOriginal509
import Yulang.GeneralDeclarativeI65I74ResidualSubgoal508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

theorem only_typed_retention_leaves_raw_detection_identical509 {p : FullProblem}
    (rows : List (RetainedEquation p.state.base)) :
    rawRootBit508 (appendExactRows509 p rows) = rawRootBit508 p := rfl

def originalSiteBeforeWrite509 {p : FullProblem} (rows : List (RetainedEquation p.state.base))
    (a : OriginalResidualSite508 (appendExactRows509 p rows)) : OriginalResidualSite508 p :=
  ⟨a.frame,a.index,a.roster,a.headArgument,a.headPattern,a.headAt,a.input,a.inputAt,
   a.written,a.binder,a.decomposition,a.nonempty,a.distinct⟩

theorem output_rows_do_not_create_a_new_original_endpoint509 {p : FullProblem}
    (rows : List (RetainedEquation p.state.base)) (s : SourceLedger502 p)
    {n fields ending} (read : AuthoredEndpoint508 (appendSourceLedger509 rows s) n fields ending) :
    AuthoredEndpoint508 s n fields ending := by
  induction read with
  | known h => exact .known h
  | front h terminal => exact .front h terminal
  | through h _ rec => exact .through h rec

theorem appended_retention_changes_no_original_raw_or_value_report509 {p : FullProblem}
    (rows : List (RetainedEquation p.state.base)) (s : SourceLedger502 p)
    (r : G07Report508) (existing : OnValueOrRaw508 r) :
    ExactResidualReport508 (appendExactRows509 p rows) (appendSourceLedger509 rows s) r ↔
      ExactResidualReport508 p s r := by
  cases r with
  | rawRoot => rfl
  | selected => exact False.elim existing
  | values k lo hi =>
    constructor
    · rintro ⟨safe,a,eq,input⟩
      exact ⟨safe,originalSiteBeforeWrite509 rows a,eq,
        ⟨input.bounds,output_rows_do_not_create_a_new_original_endpoint509 rows s input.lower,
          output_rows_do_not_create_a_new_original_endpoint509 rows s input.upper,
          input.orderedLower,input.orderedUpper⟩⟩
    · rintro ⟨safe,a,eq,input⟩
      exact ⟨safe,appendValueSite509 rows a,eq,adding_typed_outputs_keeps_the_original_residual_reads509 rows input⟩

theorem appended_retention_changes_no_accepted_raw_or_value_report509 {p : FullProblem}
    (rows : List (RetainedEquation p.state.base)) (s : SourceLedger502 p)
    (r : G07Report508) (existing : OnValueOrRaw508 r) :
    (∃ w, checkResidualScope508 (appendSourceLedger509 rows s) (.inr r) (.inr w) = true) ↔
    (∃ w, checkResidualScope508 s (.inr r) (.inr w) = true) :=
  (the_raw_and_value_lanes_meet_the_original_contract508 _ r existing).1.trans
    ((appended_retention_changes_no_original_raw_or_value_report509 rows s r existing).trans
      (the_raw_and_value_lanes_meet_the_original_contract508 s r existing).1.symm)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
