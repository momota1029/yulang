import Yulang.GeneralDeclarativeI65I74G17LiteralScope531
import Yulang.GeneralDeclarativeI65I74G17LiteralControls531
import Yulang.GeneralDeclarativeI65I74G17ConjunctiveControls531
import Yulang.GeneralDeclarativeI65I74G17FiniteCut531

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open LiteralPendingFixture531
open PendingAssociated434 (R17)

def fullActualArgumentScope531 :=
  complete_original_singleton_argument_scope531 actualEpisode531 oldActual531.rootSafe

theorem original_G17_whole_argument_checker_is_live_on_the_old_public_pending_case531 :
    summarizeOriginalDemand531 fullActualArgumentScope531 = .argumentReports [literalPendingReport531] ∧
    checkOriginalDemand531 fullActualArgumentScope531 (.argumentReports [literalPendingReport531]) = true ∧
    checkOriginalDemand531 fullActualArgumentScope531 (.argumentReports []) = false :=
  by decide +kernel

def originalUnfinishedCut531 : ConjunctiveTable531 :=
  embedSingletonGrounds531 oldTape531.table

theorem actual_C434_old_literal_cycle_has_a_finite_negative_certificate_without_dropping_rows531 :
    checkNoGroundCut531 originalUnfinishedCut531 [0,1,2] = true ∧
    finiteGrounds531 originalUnfinishedCut531 = [3] ∧
    ¬ GroundProof531 originalUnfinishedCut531 0 ∧
    (problem 8).state.core.current.ordinary.equations[1]? =
      some ⟨4,.nominal listCtor [.variable 8]⟩ := by
  have negative : checkNoGroundCut531 originalUnfinishedCut531 [0,1,2] = true := by
    decide +kernel
  refine ⟨negative,by decide +kernel,?_ ,rfl⟩
  intro known
  exact any_closed_unsupported_cut_refutes_finite_grounding531 originalUnfinishedCut531
    ((check_cut_requires_no_seed_and_a_missing_prerequisite_of_every_alternative531 ..).mp negative)
    known List.mem_cons_self

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
