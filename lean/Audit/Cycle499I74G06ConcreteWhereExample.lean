import Yulang.GeneralDeclarativeI65I74G06ConcreteEntry499
import Yulang.GeneralDeclarativeI65I74G06TwoRoleCompletion498

set_option maxHeartbeats 14000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWitnessOrigins350 (Table)
open OpenTail414.SpecX4 (rawCycleLocalProblem496)

private def realFrameReceipt499 : G06ReadFrame498 sourceProblem498 :=
  fun tokens => if tokens = [8,1,1] then some exactSite498 else none

private def exactCaptureRead499 (site : Nat) : G06ReadWire499 :=
  .capture (.refl site) (.refl site)

private def concreteWhereList499 : List G06WhereWire499 :=
  [⟨[⟨.interval 4,.interval 5⟩],exactCaptureRead499 1,exactCaptureRead499 4,exactCaptureRead499 7⟩,
   ⟨[⟨.interval 2,.interval 3⟩],exactCaptureRead499 2,exactCaptureRead499 5,exactCaptureRead499 8⟩]

private def genuineHeadToken499 : List Nat :=
  encodeG06MixedList499 [G06HeadWire499.ordinary (.direct (.particular 2))]

private def actualEnvelopeToken499 : G06FiniteWitness498 :=
  ⟨[8,1,1],encodeG06SourcePacket499 genuineHeadToken499 (encodeG06WhereList499 concreteWhereList499)⟩

private def computeAtTwoRoles499 (released : Bool) (report : G06Report498)
    (receipt : G06FiniteWitness498) : Bool :=
  checkG06ConcreteEnvelope499 sourceProblem498 (twoRoleEvidenceTable498 released) realFrameReceipt499
    (fun _ _ => false) (.inr report) (.inr receipt)

theorem actual_two_role_where_receipt_passes_the_unparameterized_g06_entry499 :
    computeAtTwoRoles499 false (.delayed exactSite498.key) actualEnvelopeToken499 = true ∧
    computeAtTwoRoles499 false (.ready exactSite498.key) actualEnvelopeToken499 = false ∧
    computeAtTwoRoles499 true (.ready exactSite498.key) actualEnvelopeToken499 = true ∧
    computeAtTwoRoles499 true (.delayed exactSite498.key) actualEnvelopeToken499 = false := by
  decide +kernel

private def wrongLexicalRows499 : List G06WhereWire499 :=
  [⟨[⟨.interval 0,.interval 5⟩],exactCaptureRead499 1,exactCaptureRead499 4,exactCaptureRead499 7⟩,
   ⟨[⟨.interval 2,.interval 3⟩],exactCaptureRead499 2,exactCaptureRead499 5,exactCaptureRead499 8⟩]

private def wrongLexicalToken499 : List Nat :=
  encodeG06SourcePacket499 genuineHeadToken499 (encodeG06WhereList499 wrongLexicalRows499)

theorem wrong_ordinal_frame_and_trailing_where_bytes_cannot_certify_original_ready499 :
    computeAtTwoRoles499 true (.ready exactSite498.key)
      {actualEnvelopeToken499 with original := [8,0,1]} = false ∧
    computeAtTwoRoles499 true (.ready exactSite498.key)
      {actualEnvelopeToken499 with localData := actualEnvelopeToken499.localData ++ [90]} = false ∧
    computeAtTwoRoles499 true (.ready exactSite498.key)
      {actualEnvelopeToken499 with localData := wrongLexicalToken499} = false :=
  by decide +kernel

private def impossibleAttachment499 : Table :=
  ⟨[⟨813904,.variable 332917⟩],[],[]⟩

theorem concrete_raw_k2_ignores_an_impossible_attachment_and_rejecting_readers499 :
    (GeneralDeclarativeWitnessOrigins350.attach rawCycleLocalProblem496.old.state.core.current.ordinary
      impossibleAttachment499).isSome = false ∧
    checkG06ConcreteEnvelope499 rawCycleLocalProblem496 impossibleAttachment499 (fun _ => none)
      (fun _ _ => false) (.inr .rawRoot) (.inr ⟨[123],[456]⟩) = true ∧
    checkG06ConcreteEnvelope499 rawCycleLocalProblem496 impossibleAttachment499 (fun _ => none)
      (fun _ _ => false) (.inr (.delayed exactSite498.key)) (.inr ⟨[123],[456]⟩) = false :=
  by decide +kernel

#print axioms actual_two_role_where_receipt_passes_the_unparameterized_g06_entry499
#print axioms wrong_ordinal_frame_and_trailing_where_bytes_cannot_certify_original_ready499
#print axioms concrete_raw_k2_ignores_an_impossible_attachment_and_rejecting_readers499

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
