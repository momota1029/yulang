import Yulang.GeneralDeclarativeI65I74G07VerifiedDagRankC415Packet515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

@[noinline] def potentialPositionTable515 (pool : List Nat) (edges : List (Nat × Nat)) :
    RankContributionIndex515 :=
  let nodes := pool.eraseDups
  let order := potentialOrderCandidate515 (collectLiteralNeighbors514 edges)
    (edges.length + 2 * nodes.length + 1) {} (nodes.map PostorderItem515.enter) []
  indexStableNatAssociation514 order.zipIdx

theorem hoisting_the_position_table_preserves_every_guessed_position515
    (pool : List Nat) (edges : List (Nat × Nat)) (n : Nat) :
    (potentialPositionTable515 pool edges).getD n 0 = guessPotential515 pool edges n := rfl

def checkedHoistedRepresentativeTable515 (pool : List Nat) (edges : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  let positions := potentialPositionTable515 pool edges
  if potentialAcceptsStrictEdges515 (fun n => positions.getD n 0) edges then
    singletonRepresentativeTable515 pool
  else fullIndexedSccRepresentativeTable515 pool edges

theorem hoisted_potential_keeps_the_same_checked_class_table_for_every_input515
    (pool : List Nat) (edges : List (Nat × Nat)) :
    checkedHoistedRepresentativeTable515 pool edges = checkedPivotRepresentativeTable515 pool edges := rfl

@[noinline] def verifiedIncomingIndex515 (edges : List (Nat × Nat)) : DirectedAdjacencyIndex514 :=
  collectLiteralNeighbors514 (reversedStrictSeed514 edges)

theorem first_order_incoming_index_keeps_every_original_incoming_list515
    (edges : List (Nat × Nat)) (n : Nat) :
    (verifiedIncomingIndex515 edges).getD n [] = incomingRowsFromEdges515 edges n := rfl

def checkedDAGWordsHoisted515 (scope : List Nat) (edges : List (Nat × Nat)) (own : Nat → Nat) :
    Option RankContributionIndex515 := do
  let edges := noSelfEdges515 edges
  let ns := scope.eraseDups
  let order := potentialOrderCandidate515 (collectLiteralNeighbors514 edges)
    (edges.length + 2 * ns.length + 1) {} (ns.map PostorderItem515.enter) []
  let positions := indexStableNatAssociation514 order.zipIdx
  if potentialAcceptsStrictEdges515 (fun n => positions.getD n 0) edges then
    let index := verifiedIncomingIndex515 edges
    let incoming := fun b => index.getD b []
    let words := buildDAGWords515 incoming own order
    if verifyLocalDAGWords515 scope incoming own (fun a => words.getD a 0) then some words else none
  else none

theorem hoisting_the_incoming_index_keeps_every_checked_DAG_table_or_fallback515
    (scope : List Nat) (edges : List (Nat × Nat)) (own : Nat → Nat) :
    checkedDAGWordsHoisted515 scope edges own = checkedDAGWords515 scope edges own := rfl

def summarizePacketRanksViaHoistedDag515 (d : ReverseSccAdjacency514) (edges : List (Nat × Nat))
    (base sites : List Nat) : RankWordIndex515 :=
  let names := base ++ sites
  let byLabel := rankContributionIndex515 d.label names
  let byName := rankContributionIndex515 id names
  match checkedDAGWordsHoisted515 d.quotientKeys edges (fun a => byLabel.getD a 0) with
  | none => summarizeAllPacketRanks515 d base sites
  | some table =>
    let incoming := verifiedIncomingIndex515 edges
    let row := fun n => table.getD n 0
    indexStableNatAssociation514 ((names.map d.label).eraseDups.map fun target =>
      let word := byName.getD target 0 ||| wordUnionOfRows515 row (incoming.getD (d.label target) [])
      (target,summarizeFromPackedRankWord515 base sites word))

theorem hoisting_executable_tables_keeps_the_entire_exact_actual_summary515
    (d : ReverseSccAdjacency514) (edges : List (Nat × Nat)) (base sites : List Nat) :
    summarizePacketRanksViaHoistedDag515 d edges base sites =
      summarizePacketRanksViaVerifiedDag515 d edges base sites := rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
