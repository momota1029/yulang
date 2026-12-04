import Yulang.GeneralDeclarativeI65I74SurfaceA2I118ByteSites620
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LeafWrite607

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (key listKey receiverType itemType RootRow NamedItemRow)
open CommonNominalFullCarrier (Ty nominal)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralDeclarativeHead320 (State Equation Models environment)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatExpressions (value)
open S5.Inspect.PostOutput (literalRow)

def Ground.toNominal : Ground → Ty
  | .nominal i => CommonNominalFullCarrier.nominal (key i) []
  | .singletonList i => CommonNominalFullCarrier.nominal listKey [.inl (CommonNominalFullCarrier.nominal (key i) [])]

def assignAfter (s : AfterState) : Assignment :=
  fun x => (((lookup s x).map Ground.toNominal).getD (nominal (key 0) []), Common.rowEmpty)

def physicalGroundProblem (q e : Nat) (xs : List ClaimedWrite) : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[RootRow q,NamedItemRow q e] ++ xs.map (fun w => literalRow w.slot (key w.value))⟩

theorem ground_fit_interprets_old_raw_equations_and_new_writes
    {q e : Nat} {xs : List ClaimedWrite} {s : AfterState} (h : Fits q e xs s) :
    Models (physicalGroundProblem q e xs) (assignAfter s) := by
  refine ⟨⟨by simp [physicalGroundProblem,PresenceNormalForm.All],by simp [physicalGroundProblem]⟩,?_⟩
  intro eq hEq
  simp only [physicalGroundProblem,List.cons_append,List.nil_append,List.mem_cons] at hEq
  rcases hEq with rfl | rfl | others
  · have qr : (assignAfter s (receiverType q)).1 = nominal listKey [.inl (nominal (key e) [])] := by
      simp [assignAfter,h.1,Ground.toNominal] <;> rfl
    have qi : (assignAfter s (itemType q)).1 = nominal (key e) [] := by
      simp [assignAfter,h.2.1,Ground.toNominal] <;> rfl
    change CommonNominalFullCarrier.Equivalent (assignAfter s (receiverType q)).1
      (nominal listKey [.inl (assignAfter s (itemType q)).1])
    rw [qr,qi]
    exact eqv_refl _
  · change CommonNominalFullCarrier.Equivalent (assignAfter s (itemType q)).1 (nominal (key e) [])
    have read : (assignAfter s (itemType q)).1 = nominal (key e) [] := by
      simp [assignAfter,h.2.1,Ground.toNominal] <;> rfl
    rw [read]
    exact eqv_refl _
  · obtain ⟨w,mem,rfl⟩ := List.mem_map.mp others
    change CommonNominalFullCarrier.Equivalent (assignAfter s w.slot).1 (nominal (key w.value) [])
    have read : (assignAfter s w.slot).1 = nominal (key w.value) [] := by
      simp [assignAfter,h.2.2 w mem,Ground.toNominal] <;> rfl
    rw [read]
    exact eqv_refl _

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
