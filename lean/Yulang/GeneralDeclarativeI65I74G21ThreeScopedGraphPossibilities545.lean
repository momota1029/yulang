import Yulang.GeneralDeclarativeI65I74G21CapturedActualGraphNoReturn545
import Yulang.GeneralDeclarativeI65I74G21CapturedEffectGraphReplay545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)

theorem an_actual_false_no_return_answer_means_every_original_fit_has_some_return
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table}
    {pos : Positions p} {topology : RowAwareTable539 n} {wire : Fin n → RowAwareNodeWire539 p n}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (live : ∃ m, ScopedFit s seed m)
    (source : checkRowAwareTable539 s pos topology wire = true) (root : Fin n) :
    checkedNoReturnAtOneFit s table pos topology wire root = some false ↔
       ∀ m, ScopedFit s seed m → ReturnsInInterpretedRows539 topology (fun _ => 0) (RowsOfOldModel539 m) root := by
  classical
  have gate := (every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    data cap seedOk (.empty,.empty)).2.1.mpr ⟨live,fun _ _ => Common.rowLe_refl _⟩
  have expr : checkedNoReturnAtOneFit s table pos topology wire root =
    some ((noReturnBatches topology root).any (blocksAllInOne s table)) := by
    unfold checkedNoReturnAtOneFit
    rw [ite_eq_left ⟨gate,source⟩]
  have real := fixed_captured_graph_has_an_actual_no_return_fit_iff_joint_blocking_check_succeeds
    data cap seedOk live source root
  rw [expr,Option.some.injEq] at real
  rw [expr,Option.some.injEq,Bool.eq_false_iff]
  apply (not_congr real).trans
  constructor
  · intro no m fit
    exact Classical.byContradiction (fun h => no ⟨m,fit,h⟩)
  · rintro yes ⟨m,fit,bad⟩
    exact bad (yes m fit)

theorem the_same_return_walk_for_every_actual_fit_implies_each_actual_fit_has_a_return
    {s : State} {seed : Model} (topology : RowAwareTable539 n) (color : Nat → Nat) (root : Fin n)
    (same : SameScopedWalk s seed topology color root) (m : Model) (fit : ScopedFit s seed m) :
    ReturnsInInterpretedRows539 topology (fun _ => 0) (RowsOfOldModel539 m) root := by
  obtain ⟨a,ha,b,hb,agree⟩ := same
  have edges := funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 topology color (fun _ => 0))
  rw [edges] at ha hb
  exact ⟨a,ha,b,hb,agree ⟨m,fit⟩⟩

theorem failure_of_original_fit_does_not_emit_a_checked_graph_yes_or_no
    {s : State} {table} {pos : Positions p} {topology : RowAwareTable539 n}
    {wire : Fin n → RowAwareNodeWire539 p n} {root : Fin n} (seed : Model)
    (failed : answerCaptured s table (.empty,.empty) = some .noModel) :
    checkedNoReturnAtOneFit s table pos topology wire root = none ∧
    materializeGraphNoReturn s seed table pos topology wire root = none := by
  simp [checkedNoReturnAtOneFit,materializeGraphNoReturn,failed]

end Yulang.G21OriginalKind535.FixedEffect545
