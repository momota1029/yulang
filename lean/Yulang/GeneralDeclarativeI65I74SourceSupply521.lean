import Yulang.GeneralDeclarativeI65I74G07SplitSourceBoundary517
import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open ResidualScope508 (G07OriginalSplitSourceProducer517 G07Goal515
  closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517)

/-- I-105 fixed supply: the verified I-103 supply and the actual
same-source winner/body producer are both premises, not additional logical rules. -/
def SourceSupply521 : Prop :=
  SourceSupply507 ∧ G07OriginalSplitSourceProducer517

theorem the_expanded_supply_retains_the_fixed_I103_supply521 (s : SourceSupply521) :
    SourceSupply507 := s.1

theorem the_expanded_supply_supplies_the_original_split_winner_and_body521 (s : SourceSupply521) :
    G07OriginalSplitSourceProducer517 := s.2

theorem the_frozen_G07_is_closed_conditional_on_the_new_supply521 (s : SourceSupply521) :
    G07Goal515 :=
  closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517 s.2

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
