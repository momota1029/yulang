import Yulang.I146FusedPublicHandoffC703

/-! Conservation and negative controls for the user-required
annotated callback on the actual fused public checker. The
occurrence tests vary the declaration identity and every weight,
not the centre type or the expected scheme of the producer. -/
namespace Yulang.I146.C703.FusedReader

open Common (Occurrence Row rowLe rowEmpty)
open CommonSignedRows (commonResidual)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I145.C697.Tail.Actual (input unitCenter target actual_row_slice)
open Yulang.I146.C698.Shared (Readback visible_member)
open Yulang.I146.C698.Shared.Assembly (explicitStop only_stop_same_independent_core_type Port Centers point)

theorem singleton_is_removed_only_by_its_resolved_identity_at_all_zero_weights
    (key : Nat) (weights : List Int) :
    rowLe (commonResidual [71] (point key weights)) rowEmpty ↔
      key=71 ∧ ∀ w ∈ weights, w=0 := by
  refine Iff.trans ?_ (visible_member 71 (key,weights))
  constructor
  · intro trimmed
    by_cases can : allHandled [71] (key,weights)
    · exact can
    · exact False.elim (trimmed (key,weights) ⟨rfl,can⟩)
  · intro yes got residual
    obtain rfl : got = (key,weights) := residual.1
    exact False.elim (residual.2 yes)

theorem the_actual_returned_annotated_scheme_exactly_distinguishes_identities_and_weights :
    ∃ rd : Readback (Port 1), read (Program.family (s := 1) explicitStop) = some rd ∧
      ∀ (key : Nat) (weights : List Int),
        (∃ env, Centers unitCenter env ∧ rd.Up 1 env (target (point key weights) rowEmpty)) ↔
          key=71 ∧ ∀ w ∈ weights, w=0 := by
  obtain ⟨r,found,all⟩ := the_same_fused_path_returns_the_annotated_callback
  refine ⟨r,found,fun key weights => ?_⟩
  have exactView := (all unitCenter (target (point key weights) rowEmpty)).symm
  have scope := (only_stop_same_independent_core_type unitCenter (target (point key weights) rowEmpty)).trans
    (actual_row_slice (point key weights) rowEmpty)
  exact exactView.trans (scope.trans (singleton_is_removed_only_by_its_resolved_identity_at_all_zero_weights key weights))

def withoutAnnotation : SymbolicEntry.Input 1 :=
  {explicitStop with ast := .lam (.handler (.only []) 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))}

theorem removing_the_written_permission_does_not_pass_the_real_reader :
    read (Program.family (s := 1) withoutAnnotation) = none := rfl

theorem the_permission_mutation_is_untypable_independently_of_any_reader :
    ∀ (v : Fin 1 → Common.Ty) (out : Computation), ¬ Typed (Program.family (s := 1) withoutAnnotation) v out := by
  intro v out typed
  change Typing (SymbolicTyping.semantics withoutAnnotation.table v) []
    (.lam (.handler (.only []) 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))) out at typed
  obtain ⟨arg,ans,h,_⟩ := (Typing.lam_iff _ _ _ _).mp typed
  obtain ⟨sig,atSig,allow,_,_,_,_,_⟩ := (Typing.handler_iff _ [.mono arg] (.only []) 0 _ _ _ ans).mp h
  cases allow

end Yulang.I146.C703.FusedReader
