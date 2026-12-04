import Yulang.GeneralDeclarativeI65I74SurfaceA2I118RowScan620
import Yulang.GeneralDeclarativeI65I74SurfaceA2I118LexProof620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located word)
open S1.File596

theorem canonical_decoder_is_complete : CanonicalFileDecoderCompleteI118 := by
  intro b f hc
  apply decoder_reads_original_canonical_layout hc
  intro a mem
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lex,order⟩ := canonical_row_lexical_and_ordered hc at'
  exact lexical_row_is_read lex order

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
