import Yulang.I146MaskedCallbackCheckedReadbackC703
import Yulang.I146UnifiedProgramReaderConformanceC703

/-! The old shared-tail grouping succeeds only when every actual
leaf has the same key. Conversely any uniform trace is literally
an existing source trace. The broader structural fallback is not a
new recognizer of source fixtures. -/
namespace Yulang.I146.C703.Masks.Callback

open Yulang.I143.C688
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (run)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (group flatten Group gather group_pieces)
open Yulang.I146.C702.Records.Policy (visitWith choosing_the_ordinary_close_recovers_every_original_visit)

variable {n : Nat} {table : Table n}

abbrev Uniform (p : Trace table) (key : Nat) : Prop :=
  ∀ k ∈ p.keysReverse, k = key

theorem all_trace_keys_are_present_at_the_shared_argument
    (p : Trace table) (j k : Nat) (seen : k ∈ p.keysReverse) :
    (.argument,[k]) ∈ p.entries j := by
  induction p generalizing j with
  | leaf op ref found perm allow tag =>
    change k ∈ [ref.declaration] at seen
    obtain rfl := List.mem_singleton.mp seen
    exact List.mem_cons_self
  | pair l r L R =>
    change k ∈ r.keysReverse++l.keysReverse at seen
    exact List.mem_append.mpr ((List.mem_append.mp seen).elim (fun m => .inr (R (j+l.count) m))
      (fun m => .inl (L j m)))

theorem a_trace_has_at_least_one_declared_permission (p : Trace table) :
    ∃ k, k ∈ p.keysReverse := by
  induction p with
  | leaf op ref found perm allow tag => exact ⟨ref.declaration,List.mem_cons_self⟩
  | pair l r L R =>
    obtain ⟨k,mem⟩ := L
    exact ⟨k,List.mem_append_right _ mem⟩

theorem any_previous_group_success_uses_one_identical_leaf_key
    (p : Trace table) (j : Nat) (g : Group (Port n)) (found : group (p.node j).effects = some g) :
    ∃ key, Uniform p key := by
  simp only [group,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨first,_,ports,scanned,rfl⟩ := found
  have allPieces := group_pieces _ _ _ scanned
  have lengths (k : Nat) (h : k ∈ p.keysReverse) : [k] = first.masked := by
    have exactPiece : (⟨Yulang.I146.C698.Shared.Name.param (Port.argument (n := n)),[k]⟩ :
        Yulang.I146.C698.Shared.IR.Piece (Port n)) ∈ flatten (p.node j).effects := by
      rw [the_actual_ir_flattens_with_its_per_leaf_masks]
      exact List.mem_map.mpr ⟨(.argument,[k]),all_trace_keys_are_present_at_the_shared_argument p j k h,rfl⟩
    rw [allPieces] at exactPiece
    obtain ⟨q,_,eq⟩ := List.mem_map.mp exactPiece
    exact (congrArg Yulang.I146.C698.Shared.IR.Piece.masked eq).symm
  obtain ⟨key,seen⟩ := a_trace_has_at_least_one_declared_permission p
  exact ⟨key,fun k h => List.cons.inj ((lengths k h).trans (lengths key seen).symm) |>.1⟩

def classifyUniform (p : Trace table) (key : Nat) (proof : Uniform p key) :
    Yulang.I146.C701.Callback.Trace table key :=
  match p with
  | .leaf op ref found perm allowed tag =>
    let same := proof ref.declaration List.mem_cons_self
    .leaf op ref found same perm (same ▸ allowed) tag
  | .pair a b =>
    .pair (classifyUniform a key (fun k h => proof k (List.mem_append_right _ h)))
      (classifyUniform b key (fun k h => proof k (List.mem_append_left _ h)))

theorem homogeneous_trace_is_the_unchanged_resolved_source
    (p : Trace table) (key : Nat) (proof : Uniform p key) :
    (classifyUniform p key proof).ast = p.ast := by
  induction p with
  | leaf _ _ _ _ _ _ => rfl
  | pair l r L R =>
    simp only [classifyUniform,Yulang.I146.C701.Callback.Trace.ast,Trace.ast]
    rw [L _,R _]

theorem ordinary_close_policy_cannot_supply_the_missing_caller_frame
    (p : Trace table) (candidate : Yulang.I146.C702.Records.Policy.Close n)
    (j : Nat) (env : List (Saved n)) :
    visitWith candidate table (.mono (.var (localName j))::env) p.ast (j+1) = none := by
  induction p with
  | leaf _ _ _ _ _ _ => rfl
  | pair l r L R =>
    simp only [Trace.ast,visitWith,bind,L,Option.bind_none]

theorem no_ordinary_family_branch_claims_a_callback_trace
    (p : Trace table) :
    FamilyReader.widthDraft (s := 1) table p.input.ast = none ∧ ordinaryDraft table p.input.ast = none := by
  have never (candidate : Yulang.I146.C702.Records.Policy.Close n) :
      visitWith candidate table [] p.input.ast 0 = none := by
    change visitWith candidate table [] (.lam p.ast) 0 = _
    simp only [visitWith,bind,ordinary_close_policy_cannot_supply_the_missing_caller_frame,Option.bind_none]
  have neither : visit table [] p.input.ast 0 = none := by
    rw [← choosing_the_ordinary_close_recovers_every_original_visit]
    exact never makeLambda
  exact ⟨by simp [FamilyReader.widthDraft,never],by simp [ordinaryDraft,run,neither]⟩

theorem old_mixed_mask_miss_is_due_to_grouping_not_to_source_rejection
    (p : Trace table) (mixed : ¬ ∃ key, Uniform p key) :
    FamilyReader.draft (s := 1) table p.input.ast = none := by
  have basic := no_ordinary_family_branch_claims_a_callback_trace p
  have no : group (p.node 0).effects = none := by
    cases choice : group (p.node 0).effects with
    | none => rfl
    | some g => exact False.elim (mixed (any_previous_group_success_uses_one_identical_leaf_key p 0 g choice))
  have impossible : portDraft table p.input.ast = none := by
    change (do
      let (node,b) ← compile table [some rootInput] p.ast (base : Build n)
      let output ← Yulang.I146.C698.Shared.Assembly.close node b
      return (⟨b.permits,output⟩ : Draft n)) = _
    rw [actual_compile_uses_declared_identities_independently p base []]
    simp only [bind,Option.bind_some,Yulang.I146.C698.Shared.Assembly.close,
      show (base : Build n).next = 0 from rfl,no,Option.bind_none]
  simp [FamilyReader.draft,selectedDraft,basic.1,basic.2,impossible]

end Yulang.I146.C703.Masks.Callback
