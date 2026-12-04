import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedReaderInputs631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderFailure631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option maxRecDepth 9000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

private theorem screenName : (rows.filter declaresMulti).mapM readMultiNameFixed = some ["Visit"] := by
  rw [multi_headers]
  have h : readMultiNameFixed viewer.emit = some "Visit" := multi_role_header_reads
  simp only [List.mapM_cons,List.mapM_nil,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem nested_authored_file_does_not_decode : decode2 file.emit.toUTF8 = none :=
  decode2_none_of_fixed_row_failure readerUTF readerFrame readerSeparation readerReverse
    readerCallLines readerP screenName readerFail

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
