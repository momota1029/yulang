import Yulang.I146CapturedRecordUseSemanticsC703

/-! Actual public readback of lexical capture: ownership comes from the
visitor's counter, and ordinary meaning is compared after the same
width discharge and shared checker as before. -/
namespace Yulang.I146.C703.Capture

open Inference (Base)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify visibleName)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C698.Alloc (WC varBounds pureBounds arrow_bounds code_bound_subst selectBounds
  names_append joinBounds code_renames_into_public)
open Yulang.I146.C701.FamilyData (existing_rename rename_code_slots lifted_name_not_visible)
open Yulang.I146.C702.Records.Policy (afterWidthDraft afterWidthReadback within_a_code_iff_all_its_names)
open Yulang.I146.C702.Records.Policy.Trees (count count_has_a_leaf)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I146.C698.Shared.Assembly (Port Centers liftName)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface existing_subst)

variable {n : Nat} {table : Table n}

theorem escaping_record_mentions_only_issued_names (fs : Spine table) (j cap : Nat)
    (issued : j < cap) : WC cap (useRecord fs j).code := by
  have domain : WC cap (.var (localName j) : Code n) := varBounds issued
  have body := when_freshened_every_referenced_slot_is_owned fs j cap issued
  have goal := pureBounds (arrow_bounds domain body)
  change WC cap (.pure (.arrow (.var (relocate fs j (localName 1))) (.var (relocate fs j (localName 1)))
    (usedFrame fs j).body.ty (usedFrame fs j).body.row))
  rw [relocating_a_saved_record_moves_its_only_surviving_formal]
  exact goal

theorem applying_record_mentions_only_issued_names (fs : Spine table) (j cap : Nat)
    (issued : j < cap) (b : Base) : WC cap (useCall fs j b).code := by
  have frame := when_freshened_every_referenced_slot_is_owned fs j cap issued
  have lit : WC cap (.pure (.base b) : Code n) := pureBounds (by intro _ no; cases no)
  have after := code_bound_subst _ (select (localName j) (.pure (.base b))) frame
    (selectBounds (localName j) _ lit)
  exact ⟨after.1,joinBounds (escaping_record_mentions_only_issued_names fs j cap issued).2 after.2⟩

theorem actual_tree_mentions_only_issued_names (fs : Spine table) (t : Tree) (j cap : Nat)
    (issued : j+span fs*count t ≤ cap) : WC cap (actual fs j t).code := by
  have stepPos : 0 < span fs := by unfold span; omega
  induction t generalizing j with
  | value =>
    exact escaping_record_mentions_only_issued_names fs j cap (by simp only [count,Nat.mul_one] at issued; omega)
  | call b =>
    exact applying_record_mentions_only_issued_names fs j cap (by simp only [count,Nat.mul_one] at issued; omega) b
  | pair l r L R =>
    simp only [count,Nat.mul_add] at issued
    have subL : j+span fs*count l ≤ cap := by omega
    have subR : j+span fs*count l+span fs*count r ≤ cap := by omega
    have joined (p q : Step n) (P : WC cap p.code) (Q : WC cap q.code) :
        WC cap (p.combine .pair q).code :=
      ⟨(names_append _ _ _).mpr ⟨P.1,Q.1⟩,joinBounds P.2 Q.2⟩
    exact joined _ _ (L j subL) (R _ subR)

theorem each_nested_capture_use_is_printable (fs : Spine table) (t : Tree) (j : Nat) :
    Existing (actual fs j t).code.ty := by
  have body := canonical_record_width_code_is_printable fs rawFormal (.var _)
  have moved (j : Nat) : Existing (usedFrame fs j).body.ty :=
    existing_rename _ (relocate fs j) body
  induction t generalizing j with
  | value => exact .arrow _ _ (.var _) (moved j)
  | call b =>
    apply existing_subst (moved j)
    intro k
    unfold select
    split
    · exact .base _
    · exact .var _
  | pair l r L R => exact .pair (L j) (R (j+span fs*count l))

def cutoff (fs : Spine table) (t : Tree) : Nat := 1+span fs+span fs*count t

def printed (fs : Spine table) (t : Tree) :
    CompTerm (Yulang.I146.C698.Shared.Name (Port n)) :=
  (actual fs (1+span fs) t).code.rename (liftName ∘ classify (cutoff fs t))

theorem actual_nested_capture_yields_the_shared_draft
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) :
    afterWidthDraft table (program fs t) = some ⟨[],printed fs t⟩ := by
  have names := code_renames_into_public (cutoff fs t) _
    (actual_tree_mentions_only_issued_names fs t (1+span fs) _ (Nat.le_refl (cutoff fs t)))
  simp only [afterWidthDraft,actual_nested_let_uses_only_the_computed_artifacts fs t known,
    bind,Option.bind_some,no_captured_use_tree_leaves_a_new_unresolved_condition,List.isEmpty_nil,true_and,printed]
  have guard := List.all_eq_true.mpr names
  unfold cutoff at guard
  rw [guard]
  rfl

theorem proposed_public_code_is_accepted_by_the_shared_checker
    (fs : Spine table) (t : Tree) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      Yulang.I146.C698.Shared.checked [] (printed fs t) = some r := by
  have surface := existing_rename _ (liftName ∘ classify (cutoff fs t))
    (each_nested_capture_use_is_printable fs t (1+span fs))
  apply checked_total_given_surface [] _ surface
  intro key here
  unfold printed at here
  rw [rename_code_slots] at here
  obtain ⟨prior,_,eq⟩ := List.mem_map.mp here
  exact False.elim (lifted_name_not_visible (classify (cutoff fs t) prior) key eq)

theorem readback_retains_independent_named_models
    (fs : Spine table) (t : Tree) (v : Fin n → Common.Ty) (p : Port n → Computation)
    (fixed : Centers v p) :
    (printed fs t).eval Common.model (Yulang.I146.C698.Shared.decode 1 p) =
      (actual fs (1+span fs) t).code.eval Common.model (decode v (fun j => p (.site j))) := by
  unfold printed
  rw [CompTerm.eval_rename]
  apply code_eval_agrees
  intro k mem
  have bound := (within_a_code_iff_all_its_names _ _).mp
    (actual_tree_mentions_only_issued_names fs t (1+span fs) _ (Nat.le_refl (cutoff fs t))) k mem
  cases k with
  | operation d => rfl
  | parameter q =>
    cases q with
    | center j => exact fixed j
    | localSlot j =>
      change j < cutoff fs t at bound
      simp [Function.comp_def,classify,bound,Yulang.I146.C698.Shared.Assembly.liftName,
        decode,Yulang.I145.C697.Named.decode,Yulang.I146.C698.Shared.decode]

theorem arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      afterWidthReadback table (program fs t) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨table,program fs t⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  obtain ⟨r,checked⟩ := proposed_public_code_is_accepted_by_the_shared_checker fs t
  have up := (Yulang.I146.C698.Shared.checked_contract _ _ _ checked).2.2
  refine ⟨r,by simpa only [afterWidthReadback,actual_nested_capture_yields_the_shared_draft fs t known,
    bind,Option.bind_some] using checked,?_⟩
  intro v out
  refine (actual_nested_capture_is_exact_for_all_named_assignments fs t known v out).trans ?_
  constructor
  · rintro ⟨q,good⟩
    let p := putCenters v (fun k : Port n => match k with
      | .site j => q j
      | _ => (.bottom,Common.rowEmpty))
    have fixed : Centers v p := centers_restored _ _
    refine ⟨p,fixed,(up 1 p out).mpr ?_⟩
    rw [readback_retains_independent_named_models fs t v p fixed]
    exact good
  · rintro ⟨p,fixed,yes⟩
    have found := (up 1 p out).mp yes
    rw [readback_retains_independent_named_models fs t v p fixed] at found
    exact ⟨fun j => p (.site j),found⟩

end Yulang.I146.C703.Capture
