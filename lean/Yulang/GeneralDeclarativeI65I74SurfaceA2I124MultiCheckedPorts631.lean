import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiAcceptance631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- Even though the frozen grammar is not forward complete, every actual
successful checker replay certifies the original byte spelling, the
queried occurrence and the two distinctly numbered position receipts.
No lexical completeness claim is used or derived here. -/
theorem checkMulti_recovers_original_actual_ports {bytes : ByteArray} {q : Nat}
    {c : NewReport} {w : MultiWire} (h : checkMulti bytes q c w = true) :
    ∃ f left right,bytes = f.emit.toUTF8 ∧ q = f.consumerRow ∧
      WrittenShape f f.consumer.first left ∧ WrittenShape f f.consumer.second right ∧
      MultiPositionsWritten f left right w := by
  obtain ⟨f,decoded,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true h)
  obtain ⟨qf,left,right,wl,wr,positions⟩ := runMulti_recovers_actual_ports ran
  exact ⟨f,left,right,decoded_multi_bytes_exact decoded,qf,wl,wr,positions⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
