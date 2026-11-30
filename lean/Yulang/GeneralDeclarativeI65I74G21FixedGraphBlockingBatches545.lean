import Yulang.GeneralDeclarativeI65I74G21ExactFixedGraphAlignment545
import Yulang.GeneralDeclarativeI65I74G21CapturedJointCounterfit545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Model State)
open CommonRoleRegularGraph (successors)
open FiniteWorklist (Path)

def writtenGraphEdges (topology : RowAwareTable539 n) :=
  successors (rowAwareGraph539 topology (fun _ => 0))

def returnCandidates (topology : RowAwareTable539 n) (root : Fin n) : List (Fin n) :=
  (writtenGraphEdges topology root).flatMap (FiniteWorklist.reachable (writtenGraphEdges topology) n)

theorem a_return_candidate_is_exactly_the_end_of_a_nonempty_written_walk
    (topology : RowAwareTable539 n) (root last : Fin n) :
    last ∈ returnCandidates topology root ↔
      ∃ first ∈ writtenGraphEdges topology root, Path (writtenGraphEdges topology) first last := by
  unfold returnCandidates
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,(FiniteWorklist.reachable_exact _ _ (List.finRange n) List.mem_finRange (by simp) _ _).mp h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,(FiniteWorklist.reachable_exact _ _ (List.finRange n) List.mem_finRange (by simp) _ _).mpr h⟩

def eitherRowDirection (p : Nat × Nat) : List SourceQuery :=
  [(.var p.1,.var p.2),(.var p.2,.var p.1)]

def graphReturnBlocks (topology : RowAwareTable539 n) (root : Fin n) : List (List SourceQuery) :=
  (returnCandidates topology root).filterMap (fun last =>
    (alignmentRows topology (last,root)).map (fun eqs => eqs.flatMap eitherRowDirection))

theorem failures_of_row_inclusions_are_exactly_failed_paired_row_equalities
    (m : Model) (qs : List (Nat × Nat)) :
    (∃ q ∈ qs.flatMap eitherRowDirection, ¬ sourceQueryHolds q m) ↔
      ¬ (∀ p ∈ qs, (m.assignment p.1).2 = (m.assignment p.2).2) := by
  classical
  constructor
  · rintro ⟨q,hq,failed⟩ all
    obtain ⟨z,hz,comp⟩ := List.mem_flatMap.mp hq
    have eq := all z hz
    simp only [eitherRowDirection,List.mem_cons,List.not_mem_nil,or_false] at comp
    rcases comp with rfl|rfl <;> apply failed
    · change Common.rowLe (m.assignment z.1).2 (m.assignment z.2).2
      rw [eq]
      exact Common.rowLe_refl _
    · change Common.rowLe (m.assignment z.2).2 (m.assignment z.1).2
      rw [eq]
      exact Common.rowLe_refl _
  · intro failed
    by_cases go : ∃ q ∈ qs.flatMap eitherRowDirection, ¬ sourceQueryHolds q m
    · exact go
    · exfalso
      apply failed
      intro z hz
      apply Common.rowLe_antisymm
      · exact Classical.byContradiction (fun no => go ⟨_,List.mem_flatMap.mpr
          ⟨z,hz,List.Mem.head _⟩,no⟩)
      · exact Classical.byContradiction (fun no => go ⟨_,List.mem_flatMap.mpr
          ⟨z,hz,List.Mem.tail _ (List.Mem.head _)⟩,no⟩)

theorem one_model_has_no_return_exactly_when_it_blocks_each_viable_endpoint
    {topology : RowAwareTable539 n} (kinded : RowAwareKinds539 topology) (m : Model) (root : Fin n) :
    (¬ ReturnsInInterpretedRows539 topology (fun _ => 0) (RowsOfOldModel539 m) root) ↔
      ∀ opts ∈ graphReturnBlocks topology root, ∃ q ∈ opts, ¬ sourceQueryHolds q m := by
  constructor
  · intro no opts h
    obtain ⟨last,tgt,data⟩ := List.mem_filterMap.mp h
    cases hAlign : alignmentRows topology (last,root) with
    | none => simp [hAlign] at data
    | some qs =>
      have eq : qs.flatMap eitherRowDirection = opts := by simpa [hAlign] using data
      subst opts
      apply (failures_of_row_inclusions_are_exactly_failed_paired_row_equalities m qs).mpr
      intro all
      have aligned : alignedMeaning (alignmentRows topology (last,root)) (RowsOfOldModel539 m) := by
        rw [hAlign]
        exact all
      have endEq := (an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
        kinded (RowsOfOldModel539 m) (last,root)).mp aligned
      obtain ⟨a,ha,walk⟩ := (a_return_candidate_is_exactly_the_end_of_a_nonempty_written_walk _ _ _).mp tgt
      exact no ⟨a,ha,last,walk,endEq⟩
  · intro all yes
    obtain ⟨a,ha,last,walk,eq⟩ := yes
    have tgt := (a_return_candidate_is_exactly_the_end_of_a_nonempty_written_walk topology root last).mpr ⟨a,ha,walk⟩
    have aligned := (an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
      kinded (RowsOfOldModel539 m) (last,root)).mpr eq
    cases hAlign : alignmentRows topology (last,root) with
    | none => simp [hAlign,alignedMeaning] at aligned
    | some qs =>
      have inList : qs.flatMap eitherRowDirection ∈ graphReturnBlocks topology root :=
        List.mem_filterMap.mpr ⟨last,tgt,by simp [hAlign]⟩
      have failed := (failures_of_row_inclusions_are_exactly_failed_paired_row_equalities m qs).mp (all _ inList)
      rw [hAlign] at aligned
      exact failed aligned

def chooseBatches : List (List SourceQuery) → List (List SourceQuery)
  | [] => [[]]
  | qs :: rest => qs.flatMap (fun q => (chooseBatches rest).map (q :: ·))

theorem selecting_a_negative_inclusion_per_reachable_endpoint_is_exact
    (m : Model) (opts : List (List SourceQuery)) :
    (∃ qs ∈ chooseBatches opts, ∀ q ∈ qs, ¬ sourceQueryHolds q m) ↔
      (∀ os ∈ opts, ∃ q ∈ os, ¬ sourceQueryHolds q m) := by
  induction opts with
  | nil => simp [chooseBatches]
  | cons qs rest ih =>
    constructor
    · rintro ⟨batch,member,neg⟩
      obtain ⟨q,hq,a⟩ := List.mem_flatMap.mp member
      obtain ⟨restBatch,hr,rfl⟩ := List.mem_map.mp a
      intro os hos
      rcases List.mem_cons.mp hos with rfl|h
      · exact ⟨q,hq,neg q (List.Mem.head _)⟩
      · exact ih.mp ⟨restBatch,hr,fun b hb => neg b (List.Mem.tail _ hb)⟩ os h
    · intro all
      obtain ⟨q,hq,no⟩ := all qs (List.Mem.head _)
      obtain ⟨tail,ht,neg⟩ := ih.mpr (fun h hh => all h (List.Mem.tail _ hh))
      refine ⟨q :: tail,List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem ht⟩,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact no
      · exact neg v h

end Yulang.G21OriginalKind535.FixedEffect545
