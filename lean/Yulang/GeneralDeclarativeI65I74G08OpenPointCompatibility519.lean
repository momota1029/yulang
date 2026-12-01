import Yulang.GeneralDeclarativeI65I74G08OpenReceiptRoundtrip519
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintFixture519

set_option maxHeartbeats 28000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

theorem the_independent_open_return_predicate_is_exactly_the_old_predicate_at_point_inputs519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (i : Nat) (point : OriginalDemandIsPoint519 p) :
    IndependentOpenReturn519 p gd pos rel coords Allowed i ↔ IndependentScopedReturn487 p gd pos rel coords Allowed i := by
  constructor
  · rintro ⟨ord,d,src,key,⟨j,root,atArg,start,gap⟩,ret⟩
    have eq := point _ (List.mem_of_getElem? start.head.actualArgument)
    let old := oldPointOfOpenStart519 start eq
    have transport {x y : Nat} (e : x = y) (a : OriginalArgumentStart486 p gd pos i x root)
        (f : IndependentScopedVisit487 rel x a.site (Allowed ord) key) :
        ∃ b : OriginalArgumentStart486 p gd pos i y root,
          IndependentScopedVisit487 rel y b.site (Allowed ord) key := by
      cases e
      exact ⟨a,f⟩
    obtain ⟨same,trail⟩ := transport (Nat.zero_add j) old gap
    exact ⟨ord,d,src,root,j,List.mk_mem_zipIdx_iff_getElem?.mpr atArg,same,key,trail,ret⟩
  · rintro ⟨ord,d,src,root,j,atArg,old,key,gap,ret⟩
    have transport {x y : Nat} (e : x = y) (a : OriginalOpenStart519 p gd pos i x root)
        (f : IndependentScopedVisit487 rel x a.site (Allowed ord) key) :
        ∃ b : OriginalOpenStart519 p gd pos i y root,
          IndependentScopedVisit487 rel y b.site (Allowed ord) key := by
      cases e
      exact ⟨a,f⟩
    obtain ⟨same,trail⟩ := transport (Nat.zero_add j).symm (forgetOldPointStart519 old) gap
    exact ⟨ord,d,src,key,⟨j,root,List.mk_mem_zipIdx_iff_getElem?.mp atArg,same,trail⟩,ret⟩

theorem successful_open_and_original_signed_point_rosters_have_identical_bits_and_priority519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, allow o k = true ↔ Allowed o k) (point : OriginalDemandIsPoint519 p)
    (op old : G05SignedReceipt489 n) (freshBits oldBits : List (Nat × Bool))
    (fresh : readOpenSignedRoster519 p gd pos rel coords allow op = some freshBits)
    (prior : ∃ plans, recheckG05FixedTape491 p gd pos rel coords allow old = some (plans,oldBits)) :
    freshBits = oldBits ∧ gateOpenRoster519 p gd pos rel coords allow op =
      gateG05FixedReceipt491 p gd pos rel coords allow old := by
  obtain ⟨plans,previous⟩ := prior
  have exact := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow op Allowed law fresh
  have before := (a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    previous Allowed law).2.2.2
  have translated : G05ExactSignedRoster489 p (IndependentScopedReturn487 p gd pos rel coords Allowed) freshBits := by
    refine ⟨exact.1,?_⟩
    intro i
    obtain ⟨o,d,b,seat,seen,correct⟩ := exact.2 i
    exact ⟨o,d,b,seat,seen,correct.trans
      (the_independent_open_return_predicate_is_exactly_the_old_predicate_at_point_inputs519
        p gd pos rel coords Allowed i point)⟩
  have same := exact_g05_signed_roster_is_unique_in_original_order489 translated before
  exact ⟨same,by simp [gateOpenRoster519,gateG05FixedReceipt491,fresh,previous,same]⟩

namespace Fixture

def oldPointStructuralProblem519 : FullProblem := liftProblem
  ⟨openStructuralProblem519.old.state,
    {openStructuralProblem519.old.root with demand :=
      {openStructuralProblem519.old.root.demand with arguments := [⟨10,10,10⟩]}}⟩

def oldPointSameReceipt519 :=
  produceOpenSignedReceipt519 oldPointStructuralProblem519 openStructuralChecked519
    openLowerDefinedPositions519 openLowerDefinedRel519 onlyActualPlainTagVisit519

theorem an_actual_point_fixture_is_accepted_with_the_same_wire_by_both_signed_gates519 :
    (oldPointSameReceipt519.map (fun r =>
      (gateOpenRoster519 oldPointStructuralProblem519 openStructuralChecked519
         openLowerDefinedPositions519 openLowerDefinedRel519 r.1 onlyActualPlainTagVisit519 r.2,
       gateG05FixedReceipt491 oldPointStructuralProblem519 openStructuralChecked519
         openLowerDefinedPositions519 openLowerDefinedRel519 r.1 onlyActualPlainTagVisit519 r.2))) =
       some (some (.allSafe [0]),some (.allSafe [0])) := by decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
