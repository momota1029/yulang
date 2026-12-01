import Yulang.GeneralDeclarativeI65I74G07DirectedWorklistData514
import Std.Data.TreeMap.Lemmas

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)
open FiniteWorklist (Path)

abbrev DirectedAdjacencyIndex514 := Std.TreeMap Nat (List Nat)

def insertLiteralNeighbor514 (tab : DirectedAdjacencyIndex514) (p : Nat × Nat) : DirectedAdjacencyIndex514 :=
  tab.insert p.1 (p.2 :: tab.getD p.1 [])

def collectLiteralNeighbors514 : List (Nat × Nat) → DirectedAdjacencyIndex514
  | [] => {}
  | p::rest => insertLiteralNeighbor514 (collectLiteralNeighbors514 rest) p

theorem an_indexed_adjacency_row_equals_the_written_outgoing_edge_list514
    (edges : List (Nat × Nat)) (a : Nat) :
    (collectLiteralNeighbors514 edges).getD a [] = outgoingLiteral514 edges a := by
  induction edges with
  | nil => simp [collectLiteralNeighbors514,outgoingLiteral514]
  | cons e rest ih =>
    rcases e with ⟨x,y⟩
    rw [collectLiteralNeighbors514,insertLiteralNeighbor514,Std.TreeMap.getD_insert]
    by_cases eq : x = a
    · subst x
      simp [outgoingLiteral514,ih]
    · simp [outgoingLiteral514,eq,ih]

def indexedStrictSuccessors514 (tab : DirectedAdjacencyIndex514) (a : Nat) (u : Option Nat) :
    List (Option Nat) := (tab.getD (u.getD a) []).map some

def indexedStrictWorklist514 (capacity : Nat) (tab : DirectedAdjacencyIndex514) (a : Nat) :
    List (Option Nat) :=
  FiniteWorklist.reachable (indexedStrictSuccessors514 tab a) (capacity+1) none

def indexedDirectedWalks514 (pool : List Nat) (edges : List (Nat × Nat)) : Graph :=
  let tab := collectLiteralNeighbors514 edges
  let capacity := pool.eraseDups.length
  fun a b => (indexedStrictWorklist514 capacity tab a).contains (some b)

theorem indexed_worklist_preserves_every_strict_original_directed_query514
    (pool : List Nat) (edges : List (Nat × Nat)) (supported : Contained (lookup edges) pool) :
    indexedDirectedWalks514 pool edges = run pool (lookup edges) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  unfold indexedDirectedWalks514 indexedStrictWorklist514
  rw [List.contains_iff_mem]
  have adj : indexedStrictSuccessors514 (collectLiteralNeighbors514 edges) a =
      successorsFromStrictStart514 edges a := by
    funext u
    simp only [indexedStrictSuccessors514,successorsFromStrictStart514,
      an_indexed_adjacency_row_equals_the_written_outgoing_edge_list514]
  rw [adj]
  simpa [strictWorklistReach514,strictWorklistScope514,Nat.add_comm] using single_source_worklist_equals_the_old_finite_strict_directed_closure514 pool edges supported a b

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
