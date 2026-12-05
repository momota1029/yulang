import EntryProof
import UpperComponents
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

open C656Fixture C656ChunkEntry C656ProducePacket C656UpperComponents
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656RetainedKernel

/-- The original source is the actual input; the decoded and solver
packets are proof witnesses, not caller-supplied input. -/
theorem exact_actual_retained656 :
    ∃ (g : GroundRelease) (v : FinalView655) (a : ProducerAnchors655) (w : ProjectionWindow655),
      runFinalView655 files q = some v ∧
      CarriesStagedUpper656 v row chosen ⟨lex,src,pick,g⟩ ∧
      checkFinalProducerAnchors655 files q v a = true ∧
      checkFinalProjection655 files q v w = true ∧
      runFinalView655 files ⟨"a.yu",12⟩ = none := by
  obtain ⟨g,prod⟩ := producer_read
  have memberWritten := (located_choice_exact655 _ _ _).mp member_read
  have staticWritten := (upper_static_exact655 _ _ _ _).mp static_read
  have stage : StagedRetainedUpper656 files q row chosen ⟨lex,src,pick,g⟩ :=
    ⟨entry,st,exact_entry_written,staticWritten,terminal_written.2.2.1.1,rfl,row_written,
      memberWritten.1,memberWritten.2,(upper_producer_exact655 _ _ _ _).mp prod⟩
  obtain ⟨v,a,w,found,kept,orig,projection⟩ := staged_upper_physical_receipts656 stage
  exact ⟨g,v,a,w,found,kept,orig,projection,wrong_row_final_none656 found rfl (by decide)⟩

#print axioms exact_actual_retained656

end C656RetainedKernel
