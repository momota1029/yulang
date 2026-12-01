import Yulang.GeneralDeclarativeI65I74G07CheckedDagWordMeaning515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

def noSelfEdges515 (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  edges.filter fun p => !(p.1 == p.2)

def incomingRowsFromEdges515 (edges : List (Nat × Nat)) : Nat → List Nat :=
  let index := collectLiteralNeighbors514 (reversedStrictSeed514 edges)
  fun b => index.getD b []

theorem incoming_index_reads_exactly_the_written_original_edges515
    (edges : List (Nat × Nat)) (a b : Nat) :
    a ∈ incomingRowsFromEdges515 edges b ↔ lookup edges a b = true := by
  unfold incomingRowsFromEdges515
  rw [an_indexed_adjacency_row_equals_the_written_outgoing_edge_list514,
    outgoing_literal_members_are_exactly_actual_directed_edges514,
    reading_the_reverse_seed_relation_reverses_exactly_each_written_edge514]

theorem incoming_graph_equals_the_literal_directed_graph515 (edges : List (Nat × Nat)) :
    edgesFromIncomingRows515 (incomingRowsFromEdges515 edges) = lookup edges := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [edgesFromIncomingRows515,List.contains_iff_mem,incoming_index_reads_exactly_the_written_original_edges515]

theorem no_self_edge_membership_keeps_every_distinct_written_edge515
    (edges : List (Nat × Nat)) (a b : Nat) :
    lookup (noSelfEdges515 edges) a b = true ↔ lookup edges a b = true ∧ a ≠ b := by
  simp only [lookup,List.contains_iff_mem,noSelfEdges515,List.mem_filter,Bool.not_eq_true',beq_eq_false_iff_ne]

def buildDAGWords515 (incoming : Nat → List Nat) (own : Nat → Nat)
    (ordered : List Nat) : RankContributionIndex515 :=
  ordered.foldl (fun index v =>
    index.insert v (own v ||| wordUnionOfRows515 (fun u => index.getD u 0) (incoming v))) {}

def verifyLocalDAGWords515 (scope : List Nat) (incoming : Nat → List Nat) (own words : Nat → Nat) : Bool :=
  scope.all fun v => words v == (own v ||| wordUnionOfRows515 words (incoming v))

def checkedDAGWords515 (scope : List Nat) (edges : List (Nat × Nat)) (own : Nat → Nat) :
    Option RankContributionIndex515 := do
  let edges := noSelfEdges515 edges
  let ns := scope.eraseDups
  let order := potentialOrderCandidate515 (collectLiteralNeighbors514 edges)
    (edges.length + 2 * ns.length + 1) {} (ns.map PostorderItem515.enter) []
  let positions := indexStableNatAssociation514 order.zipIdx
  let rank := fun n => positions.getD n 0
  if potentialAcceptsStrictEdges515 rank edges then
    let incoming := incomingRowsFromEdges515 edges
    let words := buildDAGWords515 incoming own order
    if verifyLocalDAGWords515 scope incoming own (fun a => words.getD a 0) then some words else none
  else none

theorem checked_DAG_word_lookup_is_exact_on_every_active_vertex515
    (scope : List Nat) (edges : List (Nat × Nat)) (own : Nat → Nat)
    (support : Contained (lookup edges) scope) (t : RankContributionIndex515)
    (valid : checkedDAGWords515 scope edges own = some t)
    (target bit : Nat) (h : target ∈ scope) :
    (t.getD target 0).testBit bit = true ↔
      ∃ a, (a = target ∨ Walk (lookup (noSelfEdges515 edges)) a target) ∧
        (own a).testBit bit = true := by
  let strictEdges := noSelfEdges515 edges
  let ns := scope.eraseDups
  let order := potentialOrderCandidate515 (collectLiteralNeighbors514 strictEdges)
    (strictEdges.length + 2 * ns.length + 1) {} (ns.map PostorderItem515.enter) []
  let positions := indexStableNatAssociation514 order.zipIdx
  let rank := fun a => positions.getD a 0
  let incoming := incomingRowsFromEdges515 strictEdges
  let data := buildDAGWords515 incoming own order
  let words := fun a => data.getD a 0
  change (if potentialAcceptsStrictEdges515 rank strictEdges then
      (if verifyLocalDAGWords515 scope incoming own words then some data else none) else none) = some t at valid
  split at valid
  next checked =>
    split at valid
    next eqs =>
      injection valid with equal
      subst t
      have actualSupport (a b : Nat) (existsEdge : a ∈ incoming b) : a ∈ scope ∧ b ∈ scope := by
        have bit := (incoming_index_reads_exactly_the_written_original_edges515 strictEdges a b).mp existsEdge
        exact support a b ((no_self_edge_membership_keeps_every_distinct_written_edge515 edges a b).mp bit).1
      have strict (b : Nat) (_ : b ∈ scope) (a : Nat) (existsEdge : a ∈ incoming b) : rank a < rank b := by
        have bit := (incoming_index_reads_exactly_the_written_original_edges515 strictEdges a b).mp existsEdge
        have existsPair := List.contains_iff_mem.mp bit
        have diff := ((no_self_edge_membership_keeps_every_distinct_written_edge515 edges a b).mp bit).2
        have permitted := List.all_eq_true.mp checked (a,b) existsPair
        simpa only [beq_eq_false_iff_ne.mpr diff,Bool.false_or,decide_eq_true_eq] using permitted
      have equations (a : Nat) (ha : a ∈ scope) : localDagWordEquation515 incoming own words a :=
        beq_iff_eq.mp (List.all_eq_true.mp eqs a ha)
      have meaning := each_bit_in_a_verified_DAG_word_is_exactly_carried_by_a_real_path515
        scope incoming rank own words (fun b _ a hb => (actualSupport a b hb).1)
        (fun a b hit => (actualSupport a b hit).2) strict equations target bit h
      rw [show edgesFromIncomingRows515 incoming = lookup strictEdges from incoming_graph_equals_the_literal_directed_graph515 _] at meaning
      exact meaning
    next => nomatch valid
  next => nomatch valid

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
