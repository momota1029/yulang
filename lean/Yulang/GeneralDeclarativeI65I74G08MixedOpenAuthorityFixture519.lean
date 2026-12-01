import Yulang.GeneralDeclarativeI65I74G08MixedOpenModel519
import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519

set_option maxHeartbeats 42000000
set_option maxRecDepth 49000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open CandidateTape485
open ObservationAlternatives473 (oldPosition)
open LiteralVisits473 (StepWire)
open Producer479 (Site Hop readHop)

def mixedRealOriginalTagStep519 : StepWire := ⟨.tag fixtureTag517,[.variant]⟩

def mixedLegacyOpenArgument519 : OriginalOpenStart519 mixedOpenProblem519 mixedOpenChecked519
    mixedOpenPositions519 1 0 0 :=
  (readOriginalOpenStart519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519 1 0 0).get
    (by decide +kernel)

def mixedLegacyPhysicalTagChild519 : Site mixedOpenCore519 mixedOpenPositions519 :=
  (readHop mixedLegacyOpenArgument519.site mixedRealOriginalTagStep519 1).get (by decide +kernel)

theorem the_legacy_part_of_the_mixed_example_has_an_independent_original_structural_hop519 :
    Nonempty (Hop mixedLegacyOpenArgument519.site mixedLegacyPhysicalTagChild519 mixedRealOriginalTagStep519) :=
  (Producer479.reified_hop_keeps_the_same_old_place479 (show
    readHop mixedLegacyOpenArgument519.site mixedRealOriginalTagStep519 1 =
       some mixedLegacyPhysicalTagChild519 from Option.some_get _ |>.symm)).2

/-- The witness cannot borrow the read of a different raw or visible cell.
It authorizes one literal step in this actual old source graph. It does
not fix any outcome of candidate election. -/
def IndependentlyAuthorizedMixedVisit519 (ord : Nat) (key : CandidateVisitKey485 4) : Prop :=
  ord = mixedLegacyOpenArgument519.ordinal ∧
  Nonempty (Hop mixedLegacyOpenArgument519.site mixedLegacyPhysicalTagChild519 mixedRealOriginalTagStep519) ∧
  key = ((originalVisitAnchor487 0 mixedLegacyOpenArgument519.site).withNext
    mixedRealOriginalTagStep519 mixedLegacyPhysicalTagChild519.index).key

theorem mixed_example_numeric_authority_is_exactly_its_independent_literal_tag_hop519 (ord : Nat)
    (key : CandidateVisitKey485 4) :
    mixedOpenPermission519 ord key = true ↔ IndependentlyAuthorizedMixedVisit519 ord key := by
  have physical : mixedLegacyOpenArgument519.ordinal = 2 := by decide +kernel
  have tag : ((originalVisitAnchor487 0 mixedLegacyOpenArgument519.site).withNext
    mixedRealOriginalTagStep519 mixedLegacyPhysicalTagChild519.index).key = exactOpenTagKey519 := by decide +kernel
  simp only [mixedOpenPermission519,decide_eq_true_eq,IndependentlyAuthorizedMixedVisit519,physical,tag]
  exact ⟨fun h => ⟨h.1,the_legacy_part_of_the_mixed_example_has_an_independent_original_structural_hop519,h.2⟩,
    fun h => ⟨h.1,h.2.2⟩⟩

theorem the_mixed_fixture_supplies_real_authority_but_no_signed_return_on_either_actual_candidate519 :
    IndependentlyAuthorizedMixedVisit519 2 exactOpenTagKey519 ∧
    ∀ i : Fin 2, ¬ IndependentOpenReturn519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
       openLowerDefinedRel519 [0] IndependentlyAuthorizedMixedVisit519 i.val := by
  refine ⟨(mixed_example_numeric_authority_is_exactly_its_independent_literal_tag_hop519 ..).mp (by decide +kernel),?_⟩
  have visibleCount : (visible485 mixedOpenProblem519).length = 2 := by decide +kernel
  let built := mixedOpenReceipt519.get (by decide +kernel)
  have checked : readOpenSignedRoster519 mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519
      openLowerDefinedRel519 [0] mixedOpenPermission519 built.2 = some [(1,false),(2,false)] := by decide +kernel
  have all := (the_open_signed_roster_is_exact_for_every_independent_original_return519
    mixedOpenProblem519 mixedOpenChecked519 mixedOpenPositions519 openLowerDefinedRel519 [0]
    mixedOpenPermission519 built.2 IndependentlyAuthorizedMixedVisit519
    mixed_example_numeric_authority_is_exactly_its_independent_literal_tag_hop519 checked).2
  intro i ret
  let j : Fin (visible485 mixedOpenProblem519).length := ⟨i.val,by rw [visibleCount]; exact i.isLt⟩
  obtain ⟨o,d,b,_,atBit,valid⟩ := all j
  have ok := valid.mpr ret
  have exact : ([(1,false),(2,false)] : List (Nat × Bool))[i.val]?.map Prod.snd = some false := by
    have one : i.val = 0 ∨ i.val = 1 := by omega
    rcases one with h|h <;> simp [h]
  have actual := congrArg (Option.map Prod.snd) atBit
  change ([(1,false),(2,false)] : List (Nat × Bool))[i.val]?.map Prod.snd = some b at actual
  exact Bool.noConfusion ((Option.some.inj (actual.symm.trans exact)).symm.trans ok)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
