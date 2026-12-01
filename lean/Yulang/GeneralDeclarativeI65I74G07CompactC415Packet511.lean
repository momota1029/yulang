import Yulang.GeneralDeclarativeI65I74G07CompactOldEscape511
import Yulang.GeneralDeclarativeI65I74G07C415ExactHistoricalScope511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedRows RowsWire ClosedWire VerifiedClosed replayClosed415 wholeExpr residualExpr strRow)
open GeneralDeclarativeHead320 (Equation)
open OpenTail414 (openRow intRow)

private def physicalEquationPosition511 (rows : List Equation) (wanted : Equation) : Option Nat :=
  rows.findIdx? (fun item => decide (item = wanted))

def computeHistoricalC415RowAddresses511 (p : Problem) (v : ClosedRows p.state p.root) : Option RowsWire := do
  let os := p.state.core.origins
  let rows := p.state.core.current.ordinary.equations
  let original ← os.findIdx? (fun o => o.slot == v.root)
  let whole ← physicalEquationPosition511 rows ⟨v.root,wholeExpr v.x v.intSlot v.y v.strSlot⟩
  let intPos ← physicalEquationPosition511 rows (intRow v.intSlot)
  let strPos ← physicalEquationPosition511 rows (strRow v.strSlot)
  let residual ← physicalEquationPosition511 rows ⟨v.residual,residualExpr v.y v.strSlot⟩
  let split ← physicalEquationPosition511 rows (openRow v.root v.x v.intSlot v.residual)
  pure ⟨original,whole,intPos,strPos,residual,split⟩

def computeHistoricalC415CompactPacket511 (p : Problem) : Option ClosedWire := do
  let all ← discoverOldClosedSelection511 p
  let rows ← computeHistoricalC415RowAddresses511 p all.rows
  let orig := p.state.core.current.ordinary
  let root ← deriveCompactOldEscape511 orig all.rows.root
  let first ← deriveCompactOldEscape511 orig all.rows.intSlot
  let child ← deriveCompactOldEscape511 orig all.rows.residual
  let last ← deriveCompactOldEscape511 orig all.rows.strSlot
  let w : ClosedWire := ⟨rows,all.parent.candidate.ordinal,all.child.candidate.ordinal,
    root,first,child,last⟩
  if (replayClosed415 p w).isSome then some w else none

theorem computational_C415_packet_replays_the_exact_same_independently_read_tree511
    (p : Problem) (w : ClosedWire) (produced : computeHistoricalC415CompactPacket511 p = some w) :
    ∃ v : VerifiedClosed p, replayClosed415 p w = some v ∧ discoverOldClosedSelection511 p = some v := by
  unfold computeHistoricalC415CompactPacket511 at produced
  obtain ⟨v,_,t⟩ := Option.bind_eq_some_iff.mp produced
  obtain ⟨rows,_,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨r,_,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨i,_,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨c,_,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨l,_,t⟩ := Option.bind_eq_some_iff.mp t
  dsimp only at t
  split at t
  · rename_i accepted
    cases Option.some.inj t
    obtain ⟨exact,real⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨exact,real,discovery_reproduces_every_old_verified_C415_source_object511 p _ _ real⟩
  · contradiction

namespace LegacyFixture511

theorem compact_ordinary_root_certificate_has_the_predicted_table_lengths_and_passes511 :
    (deriveCompactOldEscape511 ordinary 0).map (fun w => (w.ranks.length,w.palette.length)) =
      some (4,6) ∧
      ((deriveCompactOldEscape511 ordinary 0).map (fun w => List410.checkExactEscape ordinary 0 w)).getD false =
        true := by decide +kernel

theorem complete_compact_packet_uses_no_external_wire_and_passes_existing_c415_checker511 :
    ((computeHistoricalC415CompactPacket511 originalProblem511).map
      (fun w => ClosedResidual415.check originalProblem511 report (.closedRows w))).getD false = true := by
  decide +kernel

end LegacyFixture511
namespace HybridRankFixture511

theorem compact_packet_does_not_extend_the_historical_rank_criterion511 :
    (computeHistoricalC415CompactPacket511 exactClosedCandidateWithRankGap511).isSome = false := by
  decide +kernel

end HybridRankFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
