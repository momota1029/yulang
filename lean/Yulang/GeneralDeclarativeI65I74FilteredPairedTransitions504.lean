import Yulang.GeneralDeclarativeI65I74SourceSupplyPairedWorklist503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open FiniteWorklist (Path)

def filteredRigidMoves504 (allow : OriginProbeStep502 → Bool) : (Expr × Expr) → List (Expr × Expr)
  | (written,physical) => (rigidMoves503 written).filterMap fun step =>
      if allow step then do
        let w ← readRigidStep502 written step
        let a ← readRigidStep502 physical step
        pure (w,a)
      else none

def filteredPairedNext504 (allow : OriginProbeStep502 → Bool) (rows : List Equation)
    (current : Expr × Expr) : List (Expr × Expr) :=
  rawPhysicalChases503 rows current ++ filteredRigidMoves504 allow current

theorem filtered_rigid_edge_is_exactly_an_allowed_common_action504
    (allow : OriginProbeStep502 → Bool) (p q : Expr × Expr) :
    q ∈ filteredRigidMoves504 allow p ↔
      ∃ step, allow step = true ∧ readRigidStep502 p.1 step = some q.1 ∧
        readRigidStep502 p.2 step = some q.2 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  constructor
  · intro hit
    obtain ⟨step,_,atStep⟩ := List.mem_filterMap.mp hit
    cases allowed : allow step
    · simp [allowed] at atStep
    · simp only [allowed,ite_true,bind,Option.bind_eq_some_iff] at atStep
      obtain ⟨l,left,r,right,rfl,rfl⟩ := atStep
      exact ⟨step,allowed,left,right⟩
  · rintro ⟨step,allowed,left,right⟩
    exact List.mem_filterMap.mpr ⟨step,every_successful_rigid_step_is_in_its_computable_source_branch_list503 left,
      by simp [allowed,left,right]⟩

theorem every_filtered_edge_is_an_original_edge504
    {allow : OriginProbeStep502 → Bool} {rows : List Equation} {p q : Expr × Expr}
    (e : q ∈ filteredPairedNext504 allow rows p) : q ∈ pairedOriginNext503 rows p := by
  rcases List.mem_append.mp e with chase | step
  · exact List.mem_append_left _ chase
  · obtain ⟨_,_,left,right⟩ := (filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mp step
    exact List.mem_append_right _ (common_rigid_reads_create_a_real_synchronized_move503 left right)

theorem filtered_paths_are_original_paths504
    {allow : OriginProbeStep502 → Bool} {rows : List Equation} {p q : Expr × Expr}
    (path : Path (filteredPairedNext504 allow rows) p q) : Path (pairedOriginNext503 rows) p q := by
  induction path with
  | nil => exact .nil _
  | cons e _ later => exact .cons (every_filtered_edge_is_an_original_edge504 e) later

theorem filtered_origin_paths_recover_two_reads_and_every_filter_decision504
    {allow : OriginProbeStep502 → Bool} {rows : List Equation} {p q : Expr × Expr}
    (moves : Path (filteredPairedNext504 allow rows) p q) :
    ∃ path, OriginProbe502 [] p.1 path q.1 ∧ OriginProbe502 rows p.2 path q.2 ∧
      ∀ step ∈ path, allow step = true := by
  induction moves with
  | nil => exact ⟨[],.here,.here,fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | cons edge _ ih =>
    obtain ⟨path,written,physical,only⟩ := ih
    rcases List.mem_append.mp edge with chase|act
    · obtain ⟨name,asWritten,nameAt,row⟩ :=
        an_existing_raw_chase_does_not_advance_the_written_location503 chase
      exact ⟨path,asWritten.symm ▸ written,nameAt.symm ▸ (.chase row physical),only⟩
    · obtain ⟨step,keep,one,two⟩ := (filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mp act
      refine ⟨step::path,
        one_decoded_rigid_step_prepends_its_exact_source_path502 one written,
        one_decoded_rigid_step_prepends_its_exact_source_path502 two physical,?_⟩
      intro chosen used
      rcases List.mem_cons.mp used with rfl|later
      · exact keep
      · exact only chosen later

theorem filtered_original_probes_make_one_shared_filtered_path504
    {allow : OriginProbeStep502 → Bool} {rows : List Equation}
    {written actual targetW targetA : Expr} {path : List OriginProbeStep502}
    (source : OriginProbe502 [] written path targetW)
    (physical : OriginProbe502 rows actual path targetA) (only : ∀ step ∈ path, allow step = true) :
    Path (filteredPairedNext504 allow rows) (written,actual) (targetW,targetA) := by
  induction physical generalizing written with
  | here =>
    cases an_empty_written_probe_does_not_change_its_expression503 source
    exact .nil _
  | chase there _ later =>
    refine .cons (List.mem_append_left _ ?_) (later source only)
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨there,by simp⟩,rfl⟩
  | field _ later =>
    obtain ⟨_,one,rest⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _ ((filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mpr
      ⟨_,only _ List.mem_cons_self,one,by simp [readRigidStep502]⟩))
      (later rest (fun step h => only step (List.mem_cons_of_mem _ h)))
  | variant _ later =>
    obtain ⟨_,one,rest⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _ ((filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mpr
      ⟨_,only _ List.mem_cons_self,one,by simp [readRigidStep502]⟩))
      (later rest (fun step h => only step (List.mem_cons_of_mem _ h)))
  | primitive valid atArg _ later =>
    obtain ⟨_,one,rest⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _ ((filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mpr
      ⟨_,only _ List.mem_cons_self,one,by simp [readRigidStep502,valid,atArg]⟩))
      (later rest (fun step h => only step (List.mem_cons_of_mem _ h)))
  | nominal atArg _ later =>
    obtain ⟨_,one,rest⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _ ((filtered_rigid_edge_is_exactly_an_allowed_common_action504 ..).mpr
      ⟨_,only _ List.mem_cons_self,one,by simp [readRigidStep502,atArg]⟩))
      (later rest (fun step h => only step (List.mem_cons_of_mem _ h)))

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
