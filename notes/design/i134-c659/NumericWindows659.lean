import ActualIngress659
import DeclarationWindows659

open C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual
open C659
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000


theorem head_site_numeric659 : actual.headerSite = ⟨"h.yu",0,0,28⟩ := by cbv
theorem binder_site_numeric659 : actual.binderSite = ⟨"h.yu",0,24,26⟩ := by cbv
theorem argument_site_numeric659 : activeArgument.argumentSite = ⟨"e.yu",15,564,565⟩ := by cbv

theorem corrected_endpoint_is_head_not_binder659 :
    (physicalEdges activeArgument actual)[5]? =
      some ⟨.argument,.head,.covariance,⟨"e.yu",15,564,565⟩,⟨"h.yu",0,0,28⟩⟩ ∧
    (edges activeArgument actual)[5]? =
      some ⟨.argument,.head,.covariance,⟨"e.yu",15,564,565⟩,⟨"h.yu",0,24,26⟩⟩ := by
  constructor
  · change some (⟨.argument,.head,.covariance,activeArgument.argumentSite,actual.headerSite⟩ : Edge) = _
    rw [argument_site_numeric659,head_site_numeric659]
  · change some (⟨.argument,.head,.covariance,activeArgument.argumentSite,actual.binderSite⟩ : Edge) = _
    rw [argument_site_numeric659,binder_site_numeric659]

#print axioms head_site_numeric659
#print axioms binder_site_numeric659
#print axioms argument_site_numeric659
#print axioms corrected_endpoint_is_head_not_binder659
end C659Actual
