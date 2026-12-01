import Yulang.GeneralDeclarativeI65I74G08SupportedLocalReport517
import Yulang.GeneralDeclarativeI65I74G08WholeReportFixture517

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

theorem raw_join_rows_cannot_authorize_a_report_when_the_join_is_not_ready517 :
    checkLocalPlainWholeReport517 mergeFixtureState517 mergeFixtureRequest517
      actualLocalWholeReport517 localWholePhysicalWitness517 = true ∧
    checkVisibleLocalPlain517 mergeFixtureState517 mergeFixtureRequest517 wholeFixtureRows517
      actualLocalWholeReport517 localWholePhysicalWitness517 = true ∧
    checkVisibleLocalPlain517 mergeFixtureState517 mergeFixtureRequest517 (wholeFixtureRows517.take 3)
      actualLocalWholeReport517 localWholePhysicalWitness517 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
