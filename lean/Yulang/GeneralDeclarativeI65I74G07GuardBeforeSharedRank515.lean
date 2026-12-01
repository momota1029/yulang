import Yulang.GeneralDeclarativeI65I74G07IndexedSharedC415Packet515

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def guardAndColourActualSite515 (snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (anchor site : Nat) : Option (Nat → Nat) :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := fastStrictCallback514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => reachedAnyLiteral514 seen (fun last => alias last n)
  if reaches site then none
  else some (fun n => if alias site n then 0 else if reaches n then 1 else 2)

def makeIndexedSitePacket515 (s : Raw511) (data : ReverseSccAdjacency514)
    (base sites : List Nat) (words : RankWordIndex515) (site : Nat) (side : Nat → Nat) :
    SparseOldEscape511 :=
  let order := originalNamesInHistoricalOrder512 s site
  let position := positionInRankOrder515 base site
  let ranks := readPacketRankWordOnce515 data base sites words site position
  let scores := indexedHistoricalScores515 order data.label ranks
  sparseHistoricalCandidateWithIndexedPalette515 scores side

theorem the_historical_guard_and_pure_colour_build_factor_exactly515 (s snapshot : Raw511)
    (d : ReverseSccAdjacency514) (adj : DirectedAdjacencyIndex514) (base sites : List Nat)
    (words : RankWordIndex515) (anchor site : Nat) :
    indexedPaletteSite515 s snapshot d adj base sites words anchor site =
      (guardAndColourActualSite515 snapshot d adj anchor site).map
        (makeIndexedSitePacket515 s d base sites words site) := by
  unfold indexedPaletteSite515 guardAndColourActualSite515 makeIndexedSitePacket515
  dsimp only
  split <;> rfl

def prepareGuardedSharedAt515 (scc : Raw511 → ReverseSccAdjacency514)
    (summary : ReverseSccAdjacency514 → List Nat → List Nat → RankWordIndex515)
    (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let d := scc actual
  let adj := shapeOwnerAdjacency514 actual d.label
  let guard := guardAndColourActualSite515 actual d adj v.rows.root
  let root ← guard v.rows.root
  let integer ← guard v.rows.intSlot
  let residual ← guard v.rows.residual
  let string ← guard v.rows.strSlot
  let sites := [v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]
  let base := (historicalRawNameStream515 s).eraseDups
  let tab := summary d base sites
  let make := makeIndexedSitePacket515 s d base sites tab
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,make v.rows.root root,
    make v.rows.intSlot integer,make v.rows.residual residual,make v.rows.strSlot string⟩

theorem moving_all_pure_rank_builds_after_the_four_original_guards_preserves_preparation515
    (p : Problem) (v : VerifiedClosed p) :
    prepareGuardedSharedAt515 indexedHistoricalReverseAdjacency515 summarizeAllPacketRanks515 p v =
      prepareIndexedSharedAt515 p v := by
  unfold prepareGuardedSharedAt515 prepareIndexedSharedAt515
  simp only [the_historical_guard_and_pure_colour_build_factor_exactly515]
  let s := p.state.core.current.ordinary
  let act := trimmableGraphRelationships512 s
  let d := indexedHistoricalReverseAdjacency515 act
  let adj := shapeOwnerAdjacency514 act d.label
  let guard := guardAndColourActualSite515 act d adj v.rows.root
  cases h0 : computeHistoricalC415RowAddresses511 p v.rows with
  | none => rfl
  | some addr =>
    have reduced (site : Nat) : guardAndColourActualSite515 (trimmableGraphRelationships512 p.state.core.current.ordinary)
        (indexedHistoricalReverseAdjacency515 (trimmableGraphRelationships512 p.state.core.current.ordinary))
        (shapeOwnerAdjacency514 (trimmableGraphRelationships512 p.state.core.current.ordinary)
          (indexedHistoricalReverseAdjacency515 (trimmableGraphRelationships512 p.state.core.current.ordinary)).label)
        v.rows.root site = guard site := rfl
    rw [reduced v.rows.root,reduced v.rows.intSlot,reduced v.rows.residual,reduced v.rows.strSlot]
    cases guard v.rows.root <;> cases guard v.rows.intSlot <;>
      cases guard v.rows.residual <;> cases guard v.rows.strSlot <;> rfl

def computeGuardedSharedC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithIndexedPivots515 p).bind
    (prepareGuardedSharedAt515 indexedHistoricalReverseAdjacency515 summarizeAllPacketRanks515 p)

theorem guard_first_preserves_the_entire_accepted_or_rejected_packet515 (p : Problem) :
    computeGuardedSharedC415Packet515 p = computeIndexedSharedC415Packet515 p := by
  have prepared := funext
    (moving_all_pure_rank_builds_after_the_four_original_guards_preserves_preparation515 p)
  simp only [computeGuardedSharedC415Packet515,computeIndexedSharedC415Packet515,prepared]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
