import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereGoal583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveInference583

/-! Same-tape execution. The receipt is an original lexical event, not
a permit, a selected candidate, or a resolved where verdict. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3.NominalWhere579 (Receipt Original read)
open SolvedView583 (singletonField graphOf)
open CommonRoleGraphBisimulation (regularAt)

def recognizeProbe (a : ValueComponent) (s : Scheme) (x : Receipt) : Option Probe := do
  if x.pointSlot != a.itemSlot then none else
    let (field,child) ← singletonField (bottomInstantiation s (.inl itemNode))
    if child != retNode then none else
      if regularAt (graphOf s) itemNode then
        some ⟨x,x.pointSlot,field,a.physical child⟩
      else none

def scanWrittenSolvedWhere (t : Tape) : Option (ValueComponent × List Probe) := do
  let (a,s) ← inferWrittenRecursiveScheme t
  let xs ← read t
  let probes ← xs.mapM (recognizeProbe a s)
  pure (a,probes)

def expectedProbe (a : ValueComponent) (x : Receipt) : Probe :=
  ⟨x,x.pointSlot,a.nextLabel,a.retSlot⟩

theorem recognizeProbe_uses_the_actual_field_and_target (a : ValueComponent) (x : Receipt)
    (point : x.pointSlot = a.itemSlot) :
    recognizeProbe a (fromKnownCache a) x = some (expectedProbe a x) := by
  simp [recognizeProbe,point,known_cache_item_layer,layerOfReturn,labelLayer,singletonField,
    SolvedView583.existing_regular_graph_checker_reads_the_item_as_recursive,expectedProbe,
    ValueComponent.physical]

theorem recognizeProbe_does_not_rebind_another_point
    (a : ValueComponent) (s : Scheme) (x : Receipt)
    (wrong : x.pointSlot ≠ a.itemSlot) : recognizeProbe a s x = none := by
  simp [recognizeProbe,wrong]

theorem recognize_all_probes_in_the_original_order (a : ValueComponent) (xs : List Receipt)
    (points : ∀ x ∈ xs, x.pointSlot = a.itemSlot) :
    xs.mapM (recognizeProbe a (fromKnownCache a)) = some (xs.map (expectedProbe a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := recognizeProbe_uses_the_actual_field_and_target a x (points x List.mem_cons_self)
    have tail := ih (fun y mem => points y (List.mem_cons_of_mem _ mem))
    simp [List.mapM_cons,h,tail]

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
