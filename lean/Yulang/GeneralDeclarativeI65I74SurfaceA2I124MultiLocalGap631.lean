import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- An author-lexical pattern is lost by the frozen pattern reader;
this does not rely on a runtime native-decision axiom. -/
theorem frozen_nested_record_lexical_reader_gap :
    let p := Pat.record "n" (.record "m" (.var "a"))
    p.lex = true ∧ parsePat p.emit = none := by decide +kernel

/-- A valid neighboring grammar branch is still recovered exactly. -/
theorem frozen_single_record_reads :
    let p := Pat.record "n" (.var "a")
    parsePat p.emit = some p := by decide +kernel

/-- The row dispatch itself loses the declaration in a genuine multi role. -/
theorem frozen_nested_record_impl_row_gap :
    parseRow2 ["Visit"] "impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"" = none := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
