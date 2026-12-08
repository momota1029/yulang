import Yulang.I146MaskedCallbackCompletenessC703
import Yulang.I146CheckedReadbackTotalC700
import Yulang.I146FamilyRecordPublicC702

/-! The shared public checker accepts exactly the actual closure
draft produced for any finite masked callback trace. Both directions
are sourced independently; old symbol names are not evidence inputs. -/
namespace Yulang.I146.C703.Masks.Callback

open Core.PresenceGeneration (Comp TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared (Name extend Readback checked checked_contract)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C701.Callback (callAt)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def HasPermission (keys : List Nat) (ns : List (Name α)) : Prop :=
  ∀ k, Name.visible k ∈ ns → k ∈ keys

theorem permits_append {ks : List Nat} {l r : List (Name α)}
    (L : HasPermission ks l) (R : HasPermission ks r) :
    HasPermission ks (l++r) :=
  fun k got => (List.mem_append.mp got).elim (L k) (R k)

theorem no_visible_name_in_tail (ks : List Nat) :
    HasPermission ks (rowSlots (.var (.param Port.tail) : RowTerm (Name (Port n)))) := by
  intro k h
  cases List.mem_singleton.mp h

theorem visible_names_of_heads_only_use_their_given_list (ks : List Nat) :
    HasPermission ks (rowSlots (Yulang.I146.C698.Shared.heads (α := Port n) ks)) := by
  induction ks with
  | nil => intro _ no; cases no
  | cons k ks ih =>
    intro z has
    change Name.visible z ∈ Name.visible k :: rowSlots (Yulang.I146.C698.Shared.heads ks) at has
    rcases List.mem_cons.mp has with one | more
    · exact List.mem_cons.mpr (.inl (Name.visible.inj one))
    · exact List.mem_cons.mpr (.inr (ih z more))

theorem any_computed_head_comes_from_a_real_mask
    (xs : List (Entry (Port n))) (port : Port n) (k : Nat) (hit : k ∈ heads xs port) :
    ∃ m, (port,m) ∈ xs ∧ k ∈ m := by
  unfold heads at hit
  cases masks : occurrences xs port with
  | nil => simp [masks,common] at hit
  | cons m ms =>
    have seen : m ∈ occurrences xs port := masks ▸ List.mem_cons_self
    have got : k ∈ m := by
      have h := (key_is_captured_wherever_the_port_occurs (m::ms) (by simp) k).mp (masks ▸ hit)
      exact h m List.mem_cons_self
    exact ⟨m,(mask_occurs_iff _ _ _).mp seen,got⟩

theorem every_mask_has_its_original_permission (p : Trace table) (j : Nat)
    (port : Port n) (mask : List Nat) (real : (port,mask) ∈ p.entries j) :
    ∀ k ∈ mask, k ∈ p.keysReverse := by
  induction p generalizing j with
  | leaf op ref found perm allowed b =>
    simp only [Trace.entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at real
    rcases real with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact fun k h => h
  | pair l r L R =>
    simp only [Trace.entries,List.mem_append] at real
    intro k got
    exact (List.mem_append.mpr (real.elim (fun h => .inr (L j h k got))
      (fun h => .inl (R (j+l.count) h k got))))

theorem separate_explicit_heads_are_all_allowed (p : Trace table) (j : Nat) (port : Port n) :
    HasPermission p.keysReverse (rowSlots (headRow (p.entries j) port)) := by
  apply permits_append _ (no_visible_name_in_tail (n := n) _)
  intro k got
  have visible := visible_names_of_heads_only_use_their_given_list (n := n) (heads (p.entries j) port) k got
  obtain ⟨m,has,saw⟩ := any_computed_head_comes_from_a_real_mask _ _ _ visible
  exact every_mask_has_its_original_permission p j port m has k saw

theorem masked_result_uses_existing_types_and_no_visible_value_names (p : Trace table) (j : Nat) :
    Existing (p.node j).value ∧ HasPermission p.keysReverse (typeSlots (p.node j).value) := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ =>
    refine ⟨.union (.var _) (.base _),?_⟩
    intro _ h
    cases List.mem_singleton.mp h
  | pair l r L R =>
    refine ⟨.pair (L j).1 (R (j+l.count)).1,?_⟩
    intro k h
    rcases List.mem_append.mp h with has | has
    · exact List.mem_append_right _ ((L j).2 k has)
    · exact List.mem_append_left _ ((R (j+l.count)).2 k has)

theorem each_called_requirement_is_existing_and_permitted (p : Trace table) (j k : Nat) :
    Existing (requirement (p.entries j) (callAt k)) ∧
      HasPermission p.keysReverse (typeSlots (requirement (p.entries j) (callAt k))) := by
  refine ⟨.arrow _ _ (.base _) (.var _),?_⟩
  apply permits_append _ (separate_explicit_heads_are_all_allowed p j (.site k))
  intro _ h
  cases List.mem_singleton.mp h

theorem folded_called_requirements_are_existing_and_permitted (p : Trace table) (j : Nat)
    (sites : List Nat) (seed : Value n)
    (okay : Existing seed ∧ HasPermission p.keysReverse (typeSlots seed)) :
    let x := (sites.map callAt).foldl (fun old c => .inter old (requirement (p.entries j) c)) seed
    Existing x ∧ HasPermission p.keysReverse (typeSlots x) := by
  induction sites generalizing seed with
  | nil => exact okay
  | cons k ks ih =>
    have rhs := each_called_requirement_is_existing_and_permitted p j k
    exact ih (.inter seed (requirement (p.entries j) (callAt k))) ⟨.inter okay.1 rhs.1,permits_append okay.2 rhs.2⟩

theorem the_real_masked_draft_has_one_checked_readback (p : Trace table) :
    ∃ r : Readback (Port n), checked (emittedDraft p).allowed (emittedDraft p).code = some r := by
  have domain := folded_called_requirements_are_existing_and_permitted p 0 (List.range' 1 (p.count-1)) _
    (each_called_requirement_is_existing_and_permitted p 0 0)
  have output := masked_result_uses_existing_types_and_no_visible_value_names p 0
  apply checked_total_given_surface _ _ (.arrow _ _ domain.1 output.1)
  have approved : HasPermission p.keysReverse (codeSlots (outputCode p)) :=
    permits_append (permits_append (permits_append (permits_append domain.2
      (separate_explicit_heads_are_all_allowed p 0 .argument)) output.2)
      (no_visible_name_in_tail _)) (fun _ impossible => by cases impossible)
  exact approved

def readback (table : List (SymbolicCenter.Ref n)) (ast : Yulang.I141.C675.Resolved s) :
    Option (Readback (Port n)) := do
  let d ← Masks.draft table ast
  checked d.allowed d.code

theorem arbitrary_masked_callback_trace_has_one_exact_public_result (p : Trace table) :
    ∃ r : Readback (Port n), readback table p.input.ast = some r ∧
      ∀ v out, Typed (Program.family (s := 1) p.input) v out ↔
        ∃ env, Centers v env ∧ r.Up 1 env out := by
  have emitted := actual_masked_draft_reads_every_trace p
  obtain ⟨r,check⟩ := the_real_masked_draft_has_one_checked_readback p
  have contract := (checked_contract _ _ _ check).2.2
  refine ⟨r,by simpa only [readback,emitted,bind,Option.bind_some] using check,fun v out => ?_⟩
  constructor
  · intro original
    obtain ⟨env,centers,below⟩ := original_callback_body_yields_a_public_code_below_every_original_result p v out original
    exact ⟨env,centers,(contract 1 env out).mpr below⟩
  · rintro ⟨env,center,upper⟩
    change Fin n → Common.Ty at v
    change CommonEffectRecursiveSource.Typing (Yulang.I143.C689.SymbolicTyping.semantics table v) [] p.input.ast.embed out
    rw [← Yulang.I146.C702.Records.same_resolved_declared_signatures]
    exact structural_masked_readback_has_no_spurious_models table p.input.ast _ emitted r check v env center out upper

end Yulang.I146.C703.Masks.Callback
