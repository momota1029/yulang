import Yulang.I146RecordEscapeTreeC702

/-! Every finite pair tree of calls and escaping values has one
actual public return. Per-use slots are obtained from normal
lexical allocation and checked before numbering, not supplied by
the source or by a fixture's desired type. -/
namespace Yulang.I146.C702.Records.Policy.Trees

open Inference (Base)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify visibleName)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C698.Alloc (WC names_append joinBounds code_renames_into_public)
open Yulang.I146.C701.FamilyData (Expr existing_rename rename_code_slots lifted_name_not_visible)
open Yulang.I146.C702.Records.Open (open_record_type_is_printable)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I146.C698.Shared.Assembly (Port Centers liftName)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface existing_subst)

variable {n : Nat} {table : Table n}

theorem sound_numeric_cutoff_for_any_tree (first second : Nat) (f : Expr table)
    (j cap : Nat) (t : Tree) (all : j+count t ≤ cap) :
    WC cap (actual first second f j t).code := by
  induction t generalizing j with
  | value =>
    exact escaped_value_names_are_owned first second f j cap (by simp only [count] at all; omega)
  | call b =>
    exact application_names_are_owned first second f j cap (by simp only [count] at all; omega) b
  | pair l r L R =>
    have subL : j+count l ≤ cap := by simp only [count] at all; omega
    have subR : j+count l+count r ≤ cap := by simpa only [count,Nat.add_assoc] using all
    have a := L j subL
    have b := R (j+count l) subR
    have joined (p q : Step n) (P : WC cap p.code) (Q : WC cap q.code) :
        WC cap (p.combine .pair q).code :=
      ⟨(names_append _ _ _).mpr ⟨P.1,Q.1⟩,joinBounds P.2 Q.2⟩
    exact joined _ _ a b

theorem any_visited_escape_tree_has_only_existing_value_constructors
    (first second : Nat) (f : Expr table) (j : Nat) (t : Tree) :
    Existing (actual first second f j t).code.ty := by
  have body := open_record_type_is_printable (bindingFields first second f)
  have moved (j : Nat) : Existing (frameUsed first second f j).body.ty :=
    existing_rename _ (move 0 1 j) body
  induction t generalizing j with
  | value => exact .arrow _ _ (.var _) (moved j)
  | call b =>
    apply existing_subst (moved j)
    intro k
    unfold select
    split
    · exact .base _
    · exact .var _
  | pair l r L R => exact .pair (L j) (R (j+count l))

def printedTree (first second : Nat) (f : Expr table) (t : Tree) :
    CompTerm (Yulang.I146.C698.Shared.Name (Port n)) :=
  (actual first second f 1 t).code.rename (liftName ∘ classify (1+count t))

theorem ordinary_scope_and_empty_ledger_admit_the_tree_draft
    (first second : Nat) (f : Expr table) (t : Tree) :
    afterWidthDraft table (initial first second f t) = some ⟨[],printedTree first second f t⟩ := by
  have ok := code_renames_into_public (1+count t) _ (sound_numeric_cutoff_for_any_tree first second f 1 _ t (Nat.le_refl _))
  simp only [afterWidthDraft,actual_let_uses_exactly_one_saved_family_and_its_local_intervals,
    bind,Option.bind_some,actual_use_tree_leaves_no_unsolved_obligations,List.isEmpty_nil,true_and,printedTree]
  rw [ite_eq_left (List.all_eq_true.mpr ok)]

theorem printed_tree_is_checked
    (first second : Nat) (f : Expr table) (t : Tree) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      Yulang.I146.C698.Shared.checked [] (printedTree first second f t) = some r := by
  have surface := existing_rename _ (liftName ∘ classify (1+count t))
    (any_visited_escape_tree_has_only_existing_value_constructors first second f 1 t)
  apply checked_total_given_surface [] _ surface
  intro key here
  unfold printedTree at here
  rw [rename_code_slots] at here
  obtain ⟨prior,_,eq⟩ := List.mem_map.mp here
  exact False.elim (lifted_name_not_visible (classify (1+count t) prior) key eq)

theorem printed_tree_has_the_actual_named_semantics
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (p : Port n → Computation)
    (fixed : Centers v p) (t : Tree) :
    (printedTree first second f t).eval Common.model (Yulang.I146.C698.Shared.decode 1 p) =
      (actual first second f 1 t).code.eval Common.model (decode v (fun j => p (.site j))) := by
  unfold printedTree
  rw [CompTerm.eval_rename]
  apply code_eval_agrees
  intro k mem
  have h := (within_a_code_iff_all_its_names _ _).mp
    (sound_numeric_cutoff_for_any_tree first second f 1 _ t (Nat.le_refl _)) k mem
  cases k with
  | operation d => rfl
  | parameter q =>
    cases q with
    | center j => exact fixed j
    | localSlot j =>
      change j < 1+count t at h
      simp [Function.comp_def,classify,h,Yulang.I146.C698.Shared.Assembly.liftName,
        decode,Yulang.I145.C697.Named.decode,Yulang.I146.C698.Shared.decode]

theorem every_finite_symbolic_record_use_tree_has_one_exact_checked_return
    (first second : Nat) (f : Expr table) (t : Tree) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      afterWidthReadback table (initial first second f t) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨table,initial first second f t⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  obtain ⟨r,checked⟩ := printed_tree_is_checked first second f t
  have up := (Yulang.I146.C698.Shared.checked_contract _ _ _ checked).2.2
  refine ⟨r,by simpa only [afterWidthReadback,ordinary_scope_and_empty_ledger_admit_the_tree_draft,
    bind,Option.bind_some] using checked,?_⟩
  intro v out
  refine (actual_family_let_use_tree_is_exact_over_all_named_assignments first second f v t out).trans ?_
  constructor
  · rintro ⟨q,good⟩
    let p := putCenters v (fun k : Port n => match k with
      | .site j => q j
      | _ => (.bottom,Common.rowEmpty))
    have fixed : Centers v p := centers_restored _ _
    refine ⟨p,fixed,(up 1 p out).mpr ?_⟩
    rw [printed_tree_has_the_actual_named_semantics first second f v p fixed t]
    exact good
  · rintro ⟨p,fixed,yes⟩
    have found := (up 1 p out).mp yes
    rw [printed_tree_has_the_actual_named_semantics first second f v p fixed t] at found
    exact ⟨fun j => p (.site j),found⟩

end Yulang.I146.C702.Records.Policy.Trees
