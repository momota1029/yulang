import Yulang.I146CapturedRecordOwnershipC703

/-! Independent code interpretation through captured calls and actual
freshening. Equality of decoders is required only on surviving names,
not on the temporary interval allocated when a captured identity is read. -/
namespace Yulang.I146.C703.Capture

open Inference (Base)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (code_eval_agrees)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I146.C702.Records (plainClosure)
open Yulang.I146.C702.Records.Policy.Trees (count)
open Yulang.I146.C702.Records.UseModel (Tree Args)
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I143.C679.LetEta (pure)
open Common (rowEmpty)

variable {n : Nat} {table : Table n}

theorem relocated_body_reads_the_new_formal_only
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) :
    (usedFrame fs j).body.eval Common.model (decode v q) = model v (q j) fs := by
  rw [usedFrame]
  change ((step rawFormal fs).code.rename (relocate fs j)).eval Common.model (decode v q) = _
  rw [CompTerm.eval_rename]
  have M := record_evaluates_at_the_real_formal fs v (fun _ => q j) rawFormal
  change (step rawFormal fs).code.eval Common.model (decode v (fun _ => q j)) = model v (q j) fs at M
  rw [← M]
  apply code_eval_agrees
  intro k elem
  have side := the_saved_body_uses_no_transient_identity_slot fs k elem
  cases k with
  | operation _ => rfl
  | parameter p =>
    cases p with
    | center _ => rfl
    | localSlot i =>
      change i = 1 at side
      subst i
      change decode v q (relocate fs j (localName 1)) = q j
      rw [relocating_a_saved_record_moves_its_only_surviving_formal]
      rfl

theorem escape_uses_the_actual_fresh_formal
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) :
    (useRecord fs j).code.eval Common.model (decode v q) =
      fnValue (q j) (model v (q j) fs) rowEmpty := by
  change fnValue (decode v q (relocate fs j (localName 1)))
    ((usedFrame fs j).body.eval Common.model (decode v q)) rowEmpty = _
  rw [relocated_body_reads_the_new_formal_only,relocating_a_saved_record_moves_its_only_surviving_formal]
  rfl

theorem call_reads_the_exact_argument_and_no_transient_slot
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) (b : Base) :
    (useCall fs j b).code.eval Common.model (decode v q) = model v (pure (.base b)) fs := by
  let c := (step rawFormal fs).code
  change ((c.rename (relocate fs j)).subst (select (localName j) (.pure (.base b)))).eval
    Common.model (decode v q) = _
  rw [CompTerm.eval_subst,CompTerm.eval_rename]
  have M := record_evaluates_at_the_real_formal fs v (fun _ => pure (.base b)) rawFormal
  change c.eval Common.model (decode v (fun _ => pure (.base b))) = model v (pure (.base b)) fs at M
  rw [← M]
  apply code_eval_agrees
  intro k mem
  have side := the_saved_body_uses_no_transient_identity_slot fs k mem
  cases k with
  | operation d =>
    have no : Yulang.I145.C697.Named.Slot.operation d ≠ (localName j : Name n) := by intro h; cases h
    simp [relocate,move,select,no,CompTerm.eval] <;> rfl
  | parameter p =>
    cases p with
    | center d =>
      have no : Yulang.I145.C697.Named.Slot.parameter (Atom.center d) ≠ (localName j : Name n) := by intro h; cases h
      simp [relocate,move,select,no,CompTerm.eval] <;> rfl
    | localSlot i =>
      change i = 1 at side
      subst i
      change (select (localName j) (CompTerm.pure (.base b)) (relocate fs j (localName 1))).eval
        Common.model (decode v q) = Yulang.I143.C679.LetEta.pure (.base b)
      rw [relocating_a_saved_record_moves_its_only_surviving_formal]
      simp [select]
      rfl

def actualArguments (stride : Nat) (q : Nat → Computation) (j : Nat) : (t : Tree) → Args t
  | .value => .value (q j)
  | .call b => .call b
  | .pair l r => .pair (actualArguments stride q j l) (actualArguments stride q (j+stride*count l) r)

theorem interpreted_use_tree_matches_the_independent_arguments
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation)
    (j : Nat) (t : Tree) :
    (actual fs j t).code.eval Common.model (decode v q) =
      Yulang.I146.C702.Records.UseModel.model (fun a => model v a fs) (actualArguments (span fs) q j t) := by
  induction t generalizing j with
  | value => exact escape_uses_the_actual_fresh_formal fs v q j
  | call b => exact call_reads_the_exact_argument_and_no_transient_slot fs v q j b
  | pair l r L R =>
    have combine (a b : Step n) :
        (a.combine .pair b).code.eval Common.model (decode v q) =
          productComp (a.code.eval Common.model (decode v q)) (b.code.eval Common.model (decode v q)) :=
      Prod.ext rfl (eval_join _ _ _)
    rw [actual,combine,L,R]
    rfl

theorem arguments_only_read_independently_owned_intervals
    (stride : Nat) (pos : 0 < stride) (t : Tree) (q p : Nat → Computation) (j : Nat)
    (agreement : ∀ i, j ≤ i → i < j+stride*count t → q i = p i) :
    actualArguments stride q j t = actualArguments stride p j t := by
  induction t generalizing j with
  | value =>
    have side : j < j+stride*count .value := by simp only [count,Nat.mul_one]; omega
    exact congrArg Args.value (agreement j (Nat.le_refl _) side)
  | call _ => rfl
  | pair l r L R =>
    have h1 := L j (fun i lb ub => agreement i lb (by simp only [count,Nat.mul_add]; omega))
    have h2 := R (j+stride*count l)
      (fun i lb ub => agreement i (by omega) (by simp only [count,Nat.mul_add]; omega))
    change Args.pair (actualArguments stride q j l) (actualArguments stride q (j+stride*count l) r) = _
    rw [h1,h2]
    rfl

theorem every_ordinary_escape_instantiation_is_representable
    (stride : Nat) (pos : 0 < stride) {t : Tree} (args : Args t) (j : Nat) :
    ∃ q : Nat → Computation, actualArguments stride q j t = args := by
  induction args generalizing j with
  | value a => exact ⟨fun _ => a,rfl⟩
  | call b => exact ⟨fun _ => (.bottom,rowEmpty),rfl⟩
  | @pair l r L R ihL ihR =>
    obtain ⟨p,hp⟩ := ihL j
    obtain ⟨q,hq⟩ := ihR (j+stride*count l)
    let f : Nat → Computation := fun i => if i < j+stride*count l then p i else q i
    have left := arguments_only_read_independently_owned_intervals stride pos l f p j
      (fun _ _ ub => ite_eq_left ub)
    have right := arguments_only_read_independently_owned_intervals stride pos r f q (j+stride*count l)
      (fun _ lb _ => ite_eq_right (Nat.not_lt.mpr lb))
    refine ⟨f,?_⟩
    rw [actualArguments,left,right,hp,hq]

theorem actual_nested_capture_is_exact_for_all_named_assignments
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,program fs t⟩) v out ↔
      ∃ q : Nat → Computation, Comp.le Common.model
        ((actual fs (1+span fs) t).code.eval Common.model (decode v q)) out := by
  rw [ordinary_nested_capture_and_any_use_tree_has_its_entire_model_set fs t known v out]
  constructor
  · rintro ⟨args,ok⟩
    have pos : 0 < span fs := by unfold span; omega
    obtain ⟨q,read⟩ := every_ordinary_escape_instantiation_is_representable _ pos args (1+span fs)
    exact ⟨q,by rw [interpreted_use_tree_matches_the_independent_arguments,read]; exact ok⟩
  · rintro ⟨q,ok⟩
    rw [interpreted_use_tree_matches_the_independent_arguments] at ok
    exact ⟨actualArguments _ q _ t,ok⟩

end Yulang.I146.C703.Capture
