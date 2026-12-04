import Yulang.GeneralDeclarativeI65I74SurfaceA2I127Goal640
import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Link635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- From accepted original bytes, recover the packet in both directions,
then compare regular models in both directions under the physical
assignment and, where used, the recovered interpretation anchors. -/
theorem physical_model_bridge_i127_holds640 : ScopedPhysicalModelBridgeI127640 := by
  intro bytes q c w checked f p x l r can raw j
  refine ⟨physical_recovery_from_bytes635 checked can raw j,?_⟩
  intro pair _
  exact ⟨physical_slot_injective635 pair, lift_physical_valuation635 pair,
    read_physical_valuation635 pair, physical_graph_models635 pair,
    anchored_physical_graph_models635 pair⟩

/-- Combine the unchanged I-126 A byte correspondence with the new B.
Neither the former fixed B nor its recorded refutation is altered. -/
theorem written_and_physical_i127_holds640 : ScopedWrittenAndPhysicalI127640 :=
  ⟨written_only_i126_holds635,physical_model_bridge_i127_holds640⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
