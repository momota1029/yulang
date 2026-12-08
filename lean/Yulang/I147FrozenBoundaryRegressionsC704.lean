import Yulang.I147FrozenResidualContractC704
import Yulang.I146FusedAnnotatedScopeC703
import Yulang.I144SingleRepresentativeObstructionC694
import Yulang.I144NestedFiniteArmC695

/-! Contrast the real frozen outcome on changed resolved syntax.
The tests are consumers only and do not participate in acceptance. -/
namespace Yulang.I147.C704.Fixed.Controls

open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Outcome)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I146.C698.Shared.Assembly (explicitStop point only_stop_same_independent_core_type)
open Yulang.I145.C697.Tail.Actual (target unitCenter actual_row_slice)
open Yulang.I146.C703.FusedReader
open Common (rowEmpty)

set_option maxHeartbeats 4000000

theorem the_actual_outer_callback_return_has_the_exact_scope_for_every_weight_vector :
    let p := Program.family (s := 1) explicitStop
    ∃ a, run p = .returned [a] ∧ ∀ (key : Nat) (weights : List Int),
      a.Up unitCenter (target (point key weights) rowEmpty) ↔
      key = 71 ∧ ∀ w ∈ weights, w = 0 := by
  let p := Program.family (s := 1) explicitStop
  obtain ⟨_,a,returned⟩ := each_required_control_enters_from_source_and_really_returns_one_scheme
    p (by simp [requiredEight,p])
  have yes : a ∈ (run p).results := by rw [returned]; exact List.mem_singleton_self _
  refine ⟨a,returned,fun k ws => ?_⟩
  exact (every_actual_return_has_the_full_model_set p a yes unitCenter _).symm.trans
    ((only_stop_same_independent_core_type _ _).trans
      ((actual_row_slice _ _).trans (singleton_is_removed_only_by_its_resolved_identity_at_all_zero_weights k ws)))

theorem a_callback_whose_written_permission_was_removed_does_not_return_a_scheme :
    let p := Program.family (s := 1) withoutAnnotation
    ¬ FPrime p ∧ run p = .deferred (original p) ∧ ∀ v out, ¬ Typed p v out := by
  let p := Program.family (s := 1) withoutAnnotation
  refine ⟨?_,rfl,the_permission_mutation_is_untypable_independently_of_any_reader⟩
  intro guard
  cases guard

open Yulang.I143.C689.CapturedBatch (input)

theorem a_different_five_use_thunk_word_really_returns_one_scheme :
    acceptedAndReturned (Program.ground (n := 1) (input [true,false,true,true,false])) :=
  ⟨rfl,_,rfl⟩

theorem the_empty_thunk_word_is_not_in_the_same_source_fragment :
    let p := Program.ground (n := 1) (input [])
    ¬ FPrime p ∧ run p = .deferred (original p) := by
  refine ⟨?_,rfl⟩
  intro guard
  cases guard

theorem a_different_value_let_client_tree_really_returns_one_scheme :
    acceptedAndReturned (Program.ground (n := 1)
      (Source.valueInput (.pair .value (.pair (.call .unit) (.call .int))))) :=
  ⟨rfl,_,rfl⟩



theorem old_invariant_pair_handler_is_typed_but_stays_a_real_residual :
    let p := Yulang.I144.C694.RepresentativeObstruction.program
    ¬ FPrime p ∧ run p = .deferred (original p) ∧ ∃ out, Typed p () out := by
  let p := Yulang.I144.C694.RepresentativeObstruction.program
  have off : ¬ FPrime p := by intro h; cases h
  obtain ⟨out,typed⟩ := Yulang.I144.C694.RepresentativeObstruction.typed
  refine ⟨off,?_,out,typed⟩
  exact (outside_live_source_retains_the_actual_packet_with_all_models p off ⟨(),out,typed⟩).2.1

theorem old_nested_finite_obstruction_is_typed_but_stays_a_real_residual :
    let p := Yulang.I144.C695.NestedFinite.program
    ¬ FPrime p ∧ run p = .deferred (original p) ∧ ∃ out, Typed p () out := by
  let p := Yulang.I144.C695.NestedFinite.program
  have off : ¬ FPrime p := by intro h; cases h
  obtain ⟨out,typed⟩ := Yulang.I144.C695.NestedFinite.input_typed
  refine ⟨off,?_,out,typed⟩
  exact (outside_live_source_retains_the_actual_packet_with_all_models p off ⟨(),out,typed⟩).2.1

end Yulang.I147.C704.Fixed.Controls
