import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open Producer479 (Trail readTrail TrailWire)
open LiteralVisits473 (StepWire)

theorem a_computed_open_path_replays_without_altering_any_original_checkpoint519
    {n p gd pos i a j} (start : @OriginalOpenStart519 n p gd pos i a j)
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (visit : GeometricVisit486 p.old.state.core pos)
    (actual : Trail p.old.state.core pos rel start.site visit.moves visit.points visit.last visit.bit) :
    ∃ w : CandidatePathWire485 n, ∃ checked : OriginalOpenPath519 p gd pos rel i w,
      computeCandidatePacket486 palette a start.site visit = some w ∧
      readOriginalOpenPath519 p gd pos rel i w = some checked ∧
      checked.origin.ordinal = start.ordinal ∧ checked.origin.head = start.head ∧
      checked.sign = visit.bit ∧
      originalVisitAnchor487 w.headArgument checked.origin.site = originalVisitAnchor487 a start.site ∧
      w.trail.tail.map Prod.fst = visit.moves ∧
      w.trail.tail.map (fun x => x.2.which) = visit.points ∧
      candidateVisitKey485 w = exactGeometryKey486 a start.site visit := by
  obtain ⟨word,computed,_,_,cursor,moves,points,run⟩ :=
    direct_geometry_wire_computes_and_checks_the_same_original_signed_trail486 complete actual
  have original : (⟨visit.moves,visit.points,visit.last,visit.bit⟩ : GeometricVisit486 p.old.state.core pos) = visit := by
    cases visit
    rfl
  rw [original] at computed
  change word.cursor.which = j at cursor
  let w : CandidatePathWire485 n := ⟨a,word⟩
  let located : OriginalOpenStart519 p gd pos i w.headArgument w.trail.cursor.which := cursor.symm ▸ start
  have oldSite : located.site = start.site := by dsimp only [w,located]; cases cursor; rfl
  have oldMarks : located.ordinal = start.ordinal ∧ located.head = start.head := by
    dsimp only [w,located]
    cases cursor
    exact ⟨rfl,rfl⟩
  have sameRun : readTrail rel located.site w.trail = some (visit.last,visit.bit) := by
    rw [oldSite]
    exact run
  let seen : OriginalOpenPath519 p gd pos rel i w :=
    ⟨located,visit.last,visit.bit,(Producer479.finite_trail_wire_reflects_exact_selected_path479 sameRun).2⟩
  have observed : readOriginalOpenPath519 p gd pos rel i w = some seen := by
    unfold readOriginalOpenPath519
    rw [every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 located]
    simp only [bind,Option.bind]
    split
    · rename_i no
      rw [sameRun] at no
      cases no
    · rename_i here bit same
      cases Option.some.inj (same.symm.trans sameRun)
      rfl
  refine ⟨w,seen,by simp [computeCandidatePacket486,computed,w],observed,oldMarks.1,oldMarks.2,rfl,
    by change originalVisitAnchor487 a located.site = _; rw [oldSite],moves,points,?_⟩
  unfold candidateVisitKey485 exactGeometryKey486
  change CandidateVisitKey485.mk a _ (word.cursor.which :: _) = _
  have actions := congrArg (List.map (fun step : StepWire => (step.action,step.written))) moves
  simp only [List.map_map,Function.comp_def] at actions
  rw [cursor,actions,points]
  rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
