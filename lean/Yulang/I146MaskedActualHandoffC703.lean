import Yulang.I146MaskedUnifiedProgramReaderC703

/-! Compare the extended common checker with the actual old semantic
resume. Occurrence heads remain keyed by declaration, even if two
source declarations share the same type centre. -/
namespace Yulang.I146.C703.MaskedReader

open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program F expr variables)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C695.FamilyHandoff (run start fixed_family authentic_models)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C703.ProgramReader (Published)
open Yulang.I146.C703.Masks.Callback (Trace)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem masked_callback_trace_is_a_valid_resolved_source (p : Trace table) :
    expr table.length [.ordinary] false p.ast = true := by
  induction p with
  | leaf op ref lookup perm allows b =>
    obtain ⟨existsAt,_⟩ := List.getElem?_eq_some_iff.mp lookup
    simp [Trace.ast,expr,variables,existsAt]
  | pair l r L R =>
    simp [Trace.ast,expr,L,R]

theorem actual_mixed_handler_resume_has_the_exact_checked_models
    (p : Trace table) (consistent : Capture.Scope.consistent table = true) :
    let i : Program 1 n := .family p.input
    ∃ (recorded : Receipt i) (shown : Readback (Port n)),
      start p.input = .deferred recorded.before ∧ run p.input = .resumed recorded ∧
      read i = some shown ∧
      ∀ v out, (recorded.before.Holds v out ↔ Published i v shown out) ∧
        (recorded.plan.Up v out ↔ Published i v shown out) := by
  have inside : F (Program.family (s := 1) p.input) := by
    change (expr table.length [.ordinary] false p.ast && Capture.Scope.consistent table) = true
    exact Bool.and_eq_true_iff.mpr ⟨masked_callback_trace_is_a_valid_resolved_source p,consistent⟩
  obtain ⟨recorded,ran,received,_⟩ := fixed_family p.input inside
  obtain ⟨shown,readHere,meanings⟩ := any_finite_callback_trace_uses_the_single_masked_reader p
  refine ⟨recorded,shown,received,ran,readHere,fun v out => ?_⟩
  have first := (Yulang.I144.C690.Rejection.deferred_models recorded.before v out).trans (meanings v out)
  exact ⟨first,((authentic_models p.input recorded ran).2 v out).symm.trans first⟩

abbrev twoDistinctAtOneCenter : List (SymbolicCenter.Ref 1) := [⟨71,0⟩,⟨72,0⟩]

def previousMixedShape : Trace twoDistinctAtOneCenter :=
  .pair (.leaf 0 ⟨71,0⟩ rfl .all rfl .bool) (.leaf 1 ⟨72,0⟩ rfl .all rfl .int)

theorem the_previous_same_center_different_key_control_is_literally_preserved :
    previousMixedShape.input = Yulang.I146.C701.Callback.twoIds := rfl

theorem separate_operations_at_the_same_center_do_not_share_the_root_mask :
    Masks.heads (previousMixedShape.entries 0) (.argument : Port 1) = [] ∧
    Masks.heads (previousMixedShape.entries 0) (.site 0 : Port 1) = [71] ∧
    Masks.heads (previousMixedShape.entries 0) (.site 1 : Port 1) = [72] := ⟨rfl,rfl,rfl⟩

theorem that_real_case_now_has_an_actual_checked_return :
    ProgramReader.read (Program.family (s := 1) previousMixedShape.input) = none ∧
      Exact (Program.family (s := 1) previousMixedShape.input) := by
  have notUniform : ¬ ∃ key, Masks.Callback.Uniform previousMixedShape key := by
    rintro ⟨key,h⟩
    have a := h 71 (by decide)
    have b := h 72 (by decide)
    omega
  refine ⟨?_,any_finite_callback_trace_uses_the_single_masked_reader previousMixedShape⟩
  rw [ProgramReader.there_is_one_checked_family_route]
  change FamilyReader.readback twoDistinctAtOneCenter previousMixedShape.input.ast = none
  simp [FamilyReader.readback,Masks.Callback.old_mixed_mask_miss_is_due_to_grouping_not_to_source_rejection _ notUniform]

theorem zero_weight_must_hold_in_every_coordinate_not_just_the_first :
    Yulang.I145.C697.Tail.allHandled
      (Masks.heads (previousMixedShape.entries 0) (.site 0 : Port 1)) (71,[0,0]) ∧
    ¬ Yulang.I145.C697.Tail.allHandled
      (Masks.heads (previousMixedShape.entries 0) (.site 0 : Port 1)) (71,[0,1]) := by
  rw [separate_operations_at_the_same_center_do_not_share_the_root_mask.2.1]
  rw [Yulang.I146.C698.Shared.visible_member,Yulang.I146.C698.Shared.visible_member]
  simp

end Yulang.I146.C703.MaskedReader
