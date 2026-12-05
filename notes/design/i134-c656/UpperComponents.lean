import TerminalProof
import RosterProof
import RowProof
import ProducerProof

open C656Fixture C656ProducePacket C656Slices
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643 I133


namespace C656UpperComponents
theorem static_read : readUpperStatic655 files entry q = some st := by
  simp only [readUpperStatic655,Option.bind_eq_bind,terminal_read,roster_read,Option.bind_some,roster_tokens,ite_true,roster_clean,st]

theorem producer_read :
    ∃ g, readUpperProducer655 entry terminal row = some ⟨lex,src,pick,g⟩ := by
  obtain ⟨g,rd,owner,ann⟩ := producer_exists
  have shape : producerView655 terminal stub lex = src := rfl
  exact ⟨g,by
    simp [readUpperProducer655,stub_read,prelude_read,shape,chosen_projection,rd,owner,ann]⟩

#print axioms static_read
#print axioms row_read
#print axioms member_read
#print axioms producer_read

end C656UpperComponents
