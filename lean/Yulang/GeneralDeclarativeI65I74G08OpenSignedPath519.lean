import Yulang.GeneralDeclarativeI65I74G08OpenArgumentStart519
import Yulang.GeneralDeclarativeI65I74IndependentScopedVisitCoverage487

namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions graphOf)
open CandidateTape485
open Producer479 (Site Trail readTrail)
open LiteralVisits473 (StepWire)
open QuotientObservation471 (ReturnsUpToEquality)

structure OriginalOpenPath519 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (i : Nat) (w : CandidatePathWire485 n) where
  origin : OriginalOpenStart519 p gd pos i w.headArgument w.trail.cursor.which
  finish : Site p.old.state.core pos
  sign : Bool
  trail : Trail p.old.state.core pos rel origin.site (w.trail.tail.map Prod.fst)
    (w.trail.tail.map (fun pair => pair.2.which)) finish sign

/-- The original path wire and checker still decide the structural visit;
the new origin keeps the full requested interval independently. -/
def readOriginalOpenPath519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (i : Nat) (w : CandidatePathWire485 n) :
    Option (OriginalOpenPath519 p gd pos rel i w) := do
  let origin ← readOriginalOpenStart519 p gd pos i w.headArgument w.trail.cursor.which
  match h : readTrail rel origin.site w.trail with
  | none => none
  | some (endSite,sign) =>
    some ⟨origin,endSite,sign,(Producer479.finite_trail_wire_reflects_exact_selected_path479 h).2⟩

theorem a_read_open_signed_path_keeps_the_original_cell_and_checks_its_own_terminal_return519
    {n p gd pos rel i w} (out : @OriginalOpenPath519 n p gd pos rel i w) :
    (visible485 p)[i]? = some out.origin.head.declaration ∧
      (declared485 p)[out.origin.ordinal]? = some out.origin.head.declaration ∧
      (out.sign = true ↔ ReturnsUpToEquality (graphOf p.old.state.core pos) out.finish.index) :=
  ⟨out.origin.cell.1,out.origin.cell.2.2,
    (Producer479.declarative_trail_reads_existing_edges_and_returns_at_the_terminal479 out.trail).2⟩

theorem an_independent_open_signed_trail_produces_the_same_site_word_and_signed_end519
    {n p gd pos i a j} (origin : @OriginalOpenStart519 n p gd pos i a j)
    (rel : List (Fin n × Fin n))
    (finish : Site p.old.state.core pos) (moves : List StepWire) (points : List (Fin n)) (bit : Bool)
    (actual : Trail p.old.state.core pos rel origin.site moves points finish bit) :
    ∃ (w : CandidatePathWire485 n) (read : OriginalOpenPath519 p gd pos rel i w),
      readOriginalOpenPath519 p gd pos rel i w = some read ∧
      w.headArgument = a ∧ w.trail.cursor.which = j ∧
      read.origin.ordinal = origin.ordinal ∧ read.origin.head = origin.head ∧
      read.finish = finish ∧ read.sign = bit ∧
      w.trail.tail.map Prod.fst = moves ∧ w.trail.tail.map (fun pair => pair.2.which) = points := by
  obtain ⟨word,index,steps,coords,ran⟩ := Producer479.finite_trail_wire_replays_exact_selected_path479 actual
  change word.cursor.which = j at index
  let w : CandidatePathWire485 n := ⟨a,word⟩
  let originAt : OriginalOpenStart519 p gd pos i w.headArgument w.trail.cursor.which := index.symm ▸ origin
  have oldSite : originAt.site = origin.site := by
    dsimp only [w,originAt]
    cases index
    rfl
  have oldHead : originAt.ordinal = origin.ordinal ∧ originAt.head = origin.head := by
    dsimp only [w,originAt]
    cases index
    exact ⟨rfl,rfl⟩
  have result : readTrail rel originAt.site w.trail = some (finish,bit) := by
    rw [oldSite]
    exact ran
  refine ⟨w,⟨originAt,finish,bit,(Producer479.finite_trail_wire_reflects_exact_selected_path479 result).2⟩,?_,
    rfl,index,oldHead.1,oldHead.2,rfl,rfl,steps,coords⟩
  unfold readOriginalOpenPath519
  rw [every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 originAt]
  simp only [bind,Option.bind]
  split
  · rename_i no
    rw [result] at no
    cases no
  · rename_i got flag exact
    cases Option.some.inj (exact.symm.trans result)
    rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
