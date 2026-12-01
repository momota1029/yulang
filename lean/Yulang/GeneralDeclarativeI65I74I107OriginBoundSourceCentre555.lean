import Yulang.GeneralDeclarativeI65I74I107CandidateReadback555
import Yulang.GeneralDeclarativeI65I74I107RawCentreReadSemantics555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeI65 (AuthoredCandidate Fits Model)
open G20OriginalEnd534 (EndpointTape DirectEndpointRead acceptsEndpoints endpoint_tape_exact_direct_receipt)

def checkCentreWithOriginalOriginOrdinals555 {s q d} (candidate : AuthoredCandidate s q d)
    (endpoints : EndpointTape) (left right : List Nat) : Bool :=
  acceptsEndpoints s q d endpoints &&
    checkCandidateRawCentre555 candidate endpoints.argumentOrdinal left right

theorem source_centre_readback_preserves_the_original_occurrence_issuers_and_bound_slots555
    {s q d} (candidate : AuthoredCandidate s q d) (w : EndpointTape) (left right : List Nat)
    (ok : checkCentreWithOriginalOriginOrdinals555 candidate w left right = true) :
    ∃ direct : DirectEndpointRead s q d w,
      ∃ binder cap, readCandidateCapture555 candidate binder = some cap ∧
        IsPairedRawCentre555 s q d w.argumentOrdinal left right binder cap.center ∧
        direct.left.issuer = q.occurrence ∧ direct.right.issuer = q.occurrence ∧
        direct.left.slot = direct.arg.lower ∧ direct.right.slot = direct.arg.upper := by
  obtain ⟨pos,id⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨direct⟩ := endpoint_tape_exact_direct_receipt.mp pos
  obtain ⟨binder,cap,chosen,fit⟩ :=
    accepted_candidate_centre_replays_the_physical_paths_of_its_own_declared_head555 candidate _ _ _ id
  exact ⟨direct,binder,cap,chosen,fit,direct.issuerLeft,direct.issuerRight,direct.directLeft,direct.directRight⟩

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

def originalEndOrdinals555 : EndpointTape :=
  ⟨decl.id,0,0,1⟩

theorem the_original_endpoint_issuer_route_accepts_only_the_correctly_positioned_named_centre555 :
    checkCentreWithOriginalOriginOrdinals555 originalCandidate originalEndOrdinals555 [0,1,2] [3,4,5] = true ∧
    checkCentreWithOriginalOriginOrdinals555 originalCandidate
      { originalEndOrdinals555 with lowerOrdinal := 1, upperOrdinal := 0 } [0,1,2] [3,4,5] = false ∧
    checkCentreWithOriginalOriginOrdinals555 reboundCandidate31_555 originalEndOrdinals555 [0,1,2] [3,4,5] = false := by
  decide +kernel

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
