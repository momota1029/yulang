import Yulang.GeneralDeclarativeI65I74G21OldSignedProducerBoundary536
import Yulang.GeneralDeclarativeI65I74G21AutomaticRosterFixture536

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
namespace Yulang.G21OriginalKind535.RosterFixture536

open GeneralDeclarativeI65.I72.PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.CandidateTape485 (CandidateVisitKey485)
open GeneralDeclarativeI65.I72.WholeMerge517 (produceOpenSignedReceipt519)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def firstLiteral536 : Expr :=
  .nominal 9 [.variable 6,.variable 10,.variable 11,.primitive (.scalar .int) []]

theorem actual_native_roster_is_computed_but_old_global_signed_producer_has_no_certificate536
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    (discoverRoster536 p).map List.length = some 2 ∧
    projectOriginalMixedHead p.old.state.core p.old.root (ActualPair.firstCell.wire 0) Fixture.complete =
      some firstLiteral536 ∧
    produceOpenSignedReceipt519 p gd pos rel permit = none := by
  have accepted : projectOriginalMixedHead p.old.state.core p.old.root (ActualPair.firstCell.wire 0)
      Fixture.complete = some firstLiteral536 := rfl
  exact ⟨rfl,accepted,successful_nonunary_actual_input_blocks_the_old_complete_signed_producer536
    accepted (by decide) gd pos rel permit⟩

end Yulang.G21OriginalKind535.RosterFixture536
