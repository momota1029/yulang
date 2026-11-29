import Yulang.GeneralDeclarativeI65I74G07SharedRankWords515
import Yulang.GeneralDeclarativeI65I74G07SharedSearchC415Packet515

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

/-- Exact C514 order and scores, with indexed rather than linear class score reads. -/
def indexedHistoricalScores515 (names : List Nat) (label rank : Nat → Nat) : List (Nat × Nat) :=
  let keys := (names.map label).eraseDups
  let indexed := indexStableNatAssociation514 (cacheHistoricalRankValues514 keys rank)
  names.map fun n => (n,(indexed[label n]?).getD 0)

theorem class_score_index_preserves_every_scored_row_in_order515
    (names : List Nat) (label rank : Nat → Nat) :
    indexedHistoricalScores515 names label rank = cacheHistoricalRankValuesByClass514 names label rank := by
  unfold indexedHistoricalScores515 cacheHistoricalRankValuesByClass514
  simp only [tree_index_reads_the_same_first_original_association_even_with_repeats514]

def deriveWithRankWordSummary515 (s snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (base sites : List Nat) (words : RankWordIndex515)
    (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := fastStrictCallback514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => reachedAnyLiteral514 seen (fun last => alias last n)
  if reaches site then none
  else
    let order := originalNamesInHistoricalOrder512 s site
    let position := positionInRankOrder515 base site
    let ranks := readPacketRankWordOnce515 data base sites words site position
    let scores := indexedHistoricalScores515 order data.label ranks
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateFromScoredRows514 scores side)

theorem summarizing_words_and_site_bits_preserves_the_complete_old_site_output515
    (s snapshot : Raw511) (d : ReverseSccAdjacency514) (adj : DirectedAdjacencyIndex514)
    (sites : List Nat) (anchor site : Nat) (h : site ∈ sites) :
    let base := (historicalRawNameStream515 s).eraseDups
    deriveWithRankWordSummary515 s snapshot d adj base sites (summarizeAllPacketRanks515 d base sites)
      anchor site = deriveOnlyActualReachedShape514 s snapshot d adj anchor site := by
  let base := (historicalRawNameStream515 s).eraseDups
  have words : readPacketRankWordOnce515 d base sites (summarizeAllPacketRanks515 d base sites)
      site (positionInRankOrder515 base site) =
      fastOneClassRankMask514 (originalNamesInHistoricalOrder512 s site) d := by
    rw [historical_site_names_are_an_exact_front_insertion515]
    exact funext fun target =>
      read_packet_word_matches_the_exact_site_word515 d (historicalRawNameStream515 s) sites site target h
  simp only [deriveWithRankWordSummary515,deriveOnlyActualReachedShape514,
    class_score_index_preserves_every_scored_row_in_order515,words,base]

def prepareSharedWordsAt515 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let data := historicalReverseAdjacency514 actual
  let adj := shapeOwnerAdjacency514 actual data.label
  let sites := [v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]
  let base := (historicalRawNameStream515 s).eraseDups
  let tab := summarizeAllPacketRanks515 data base sites
  let rank := deriveWithRankWordSummary515 s actual data adj base sites tab v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem exact_word_reindexing_keeps_every_prepared_C415_packet515 (p : Problem) (v : VerifiedClosed p) :
    prepareSharedWordsAt515 p v = prepareFastIndexedVisitsAt514 p v := by
  let sites := [v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let d := historicalReverseAdjacency514 actual
  let adj := shapeOwnerAdjacency514 actual d.label
  have exactAt (site) (hit : site ∈ sites) :=
    summarizing_words_and_site_bits_preserves_the_complete_old_site_output515 s actual d adj sites v.rows.root site hit
  have h1 := exactAt v.rows.root (by simp [sites])
  have h2 := exactAt v.rows.intSlot (by simp [sites])
  have h3 := exactAt v.rows.residual (by simp [sites])
  have h4 := exactAt v.rows.strSlot (by simp [sites])
  dsimp only [sites,s,actual,d,adj] at h1 h2 h3 h4
  simp only [prepareSharedWordsAt515,prepareFastIndexedVisitsAt514,h1,h2,h3,h4]

def computeSharedWordsC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithFastIndexedVisits514 p).bind (prepareSharedWordsAt515 p)

theorem sharing_rank_words_keeps_every_complete_C415_wire_and_rejection515 (p : Problem) :
    computeSharedWordsC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  have prepare := funext (exact_word_reindexing_keeps_every_prepared_C415_packet515 p)
  simp only [computeSharedWordsC415Packet515,computeFastIndexedVisitsC415Packet514,prepare]

theorem each_shared_word_wire_replays_to_the_independent_original_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeSharedWordsC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← sharing_rank_words_keeps_every_complete_C415_wire_and_rejection515]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
