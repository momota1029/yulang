import Yulang.GeneralDeclarativeI65I74G21CertifiedVisibleUnionQuery544
import Yulang.GeneralDeclarativeI65I74G21CertifiedVisibleUnionReplay544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem every_successful_certified_lowering_has_the_same_row_sign_if_the_original_state_can_fit544
    (left right : ExactOriginalVisibleCompiler544) {s : State} {m : Model}
    {cs ds ls rs lv rv}
    (l : compileCertifiedVisibleFrame544 left s = some (cs,ls,lv))
    (r : compileCertifiedVisibleFrame544 right s = some (ds,rs,rv))
    (fit : Fits s m) (a b : RowTerm Nat) :
    queryCertifiedVisibleUnion544 left s a b = queryCertifiedVisibleUnion544 right s a b := by
  have leftSem := certified_visible_union_query_is_exact_in_all_actual_original_models544
    left l (every_original_fit_checks_the_certified_visible_projection544 left l fit).1 a b
  have rightSem := certified_visible_union_query_is_exact_in_all_actual_original_models544
    right r (every_original_fit_checks_the_certified_visible_projection544 right r fit).1 a b
  have both := leftSem.trans rightSem.symm
  simp only [queryCertifiedVisibleUnion544,l,r,Option.map_some,Option.some.injEq] at both ⊢
  exact Bool.eq_iff_iff.mpr both

theorem every_successful_certified_lowering_has_the_same_original_graph_signs_when_a_fit_exists544
    (left right : ExactOriginalVisibleCompiler544) {s : State} {m : Model}
    {cs ds ls rs lv rv} {pos : Positions p} {table : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n}
    (l : compileCertifiedVisibleFrame544 left s = some (cs,ls,lv))
    (r : compileCertifiedVisibleFrame544 right s = some (ds,rs,rv))
    (fit : Fits s m) (source : checkRowAwareTable539 s pos table wires = true) (root : Fin n)
    (answer : Bool) :
    (∃ (len : Nat) (w : Wire n len),
      replayCertifiedVisibleUnionOriginal544 left s pos table wires root w = some answer) ↔
    (∃ (len : Nat) (w : Wire n len),
      replayCertifiedVisibleUnionOriginal544 right s pos table wires root w = some answer) := by
  have lc := certified_visible_value_union_replay_has_both_original_only_signs544 left l
    (every_original_fit_checks_the_certified_visible_projection544 left l fit).1 source root
  have rc := certified_visible_value_union_replay_has_both_original_only_signs544 right r
    (every_original_fit_checks_the_certified_visible_projection544 right r fit).1 source root
  cases answer
  · exact lc.2.trans rc.2.symm
  · exact lc.1.trans rc.1.symm

end Yulang.G21OriginalKind535
