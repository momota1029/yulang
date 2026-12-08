import Yulang.I146RecordEscapeVisitC702
import Yulang.I146PolymorphicRecordUseModelsC702

/-! Merge the independent ordinary let models with the actual
width-repaired visited record closure. The prototype treats all
resolved family centre valuations uniformly. -/
namespace Yulang.I146.C702.Records.Policy

open Inference (Base)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I143.C688
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter
open Yulang.I145.C698.Relation (updateSlot)
open Yulang.I146.C701.FamilyData (Expr named_eval_is_model)
open Yulang.I146.C702.Records.Open (recordAst recordStep plain Allowed record_body_has_only_one_formal_place
  repaired_record_lambda_has_its_independent_typing_models)
open Yulang.I146.C702.Records.UseModel (Tree Args LambdaModels MonoBody model)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I143.C679.LetEta (pure)
open Common (rowEmpty rowJoin)

variable {n : Nat} {table : Table n}

def makeRecord (first second : Nat) (field : Computation) (a : Computation) : Computation :=
  (Common.record first field.1 (Common.record second a.1 Common.model.exactEmpty),
    rowJoin field.2 a.2)

theorem make_record_mono (first second : Nat) (field : Computation) : MonoBody (makeRecord first second field) := by
  intro a b h
  exact ⟨Common.common_record_mono first (Common.subtype_refl _)
    (Common.common_record_mono second h.1 (Common.subtype_refl _)),
    Yulang.I145.C697.ActionScope.join_down (Common.rowLe_refl _) h.2⟩

theorem actual_open_two_fields_are_read_at_the_named_local
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation) :
    (recordStep (bindingFields first second f)).code.eval Common.model (decode v q) =
      makeRecord first second (f.model v) (q 0) := by
  let free := f.step.code
  change (Common.record first (free.ty.eval Common.model (decode v q))
      (Common.record second (q 0).1 Common.model.exactEmpty),
    (join free.row (join (.var (localName 0)) .empty)).eval Common.model (decode v q)) = _
  have row' : join (.var (localName 0 : Name n)) .empty = .var (localName 0) := rfl
  rw [row',eval_join]
  have A := named_eval_is_model f v q
  change free.eval Common.model (decode v q) = f.model v at A
  exact congrArg (fun x : Computation => makeRecord first second x (q 0)) A

theorem closure_at_a_formal_has_the_expected_value_and_rows
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation) :
    (stored first second f).code.eval Common.model (decode v q) =
      fnValue (q 0) (makeRecord first second (f.model v) (q 0)) rowEmpty := by
  have m := actual_open_two_fields_are_read_at_the_named_local first second f v q
  change fnValue (q 0) ((recordStep (bindingFields first second f)).code.eval Common.model (decode v q)) rowEmpty = _
  rw [m]

theorem every_typing_of_the_bound_record_lambda_has_a_formal_model
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) :
    LambdaModels (Yulang.I143.C689.SymbolicTyping.semantics table v) []
      (recordAst (bindingFields first second f)).embed (makeRecord first second (f.model v)) := by
  intro out
  let q : Nat → Computation := fun _ => (.bottom,rowEmpty)
  have got := repaired_record_lambda_has_its_independent_typing_models (bindingFields first second f) v q out
  change Typing _ [] (.lam (recordAst (bindingFields first second f)).embed) out ↔ _
  refine got.trans (exists_congr fun a => ?_)
  change Comp.le Common.model ((stored first second f).code.eval Common.model (decode v (updateSlot q 0 a))) out ↔ _
  rw [closure_at_a_formal_has_the_expected_value_and_rows]
  rfl

def clients (b c : Base) : Tree := .pair .value (.pair (.call b) (.call c))

def predicted (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (a : Computation) (b c : Base) :
    Computation :=
  model (makeRecord first second (f.model v)) (Args.pair (.value a) (.pair (.call b) (.call c)))

theorem ordinary_polymorphic_escape_and_two_calls_have_exact_models
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (b c : Base) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,useTwiceAndEscape first second f b c⟩) v out ↔
      ∃ a, Comp.le Common.model (predicted first second f v a b c) out := by
  let F := makeRecord first second (f.model v)
  change Typing (Yulang.I143.C689.SymbolicTyping.semantics table v) []
    (.letE (.lam (recordAst (bindingFields first second f)).embed) (clients b c).ast) out ↔ _
  refine (UseModel.any_ordinary_let_use_tree_has_the_exact_independent_models _ [] F
    (make_record_mono _ _ _) _ (every_typing_of_the_bound_record_lambda_has_a_formal_model first second f v)
      (clients b c) out).trans ?_
  constructor
  · intro h
    obtain ⟨w,typed⟩ := h
    cases w with
    | pair chosen rest =>
      cases chosen with
      | value a =>
        cases rest with
        | pair callB callC =>
          cases callB
          cases callC
          exact ⟨a,typed⟩
  · rintro ⟨a,h⟩
    exact ⟨.pair (.value a) (.pair (.call b) (.call c)),h⟩

def atUse (q : Nat → Computation) (j : Nat) : Nat → Computation := updateSlot q 0 (q j)

theorem decoder_after_freshening_from_zero (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) :
    (fun k => decode v q (move 0 1 j k)) = decode v (atUse q j) := by
  funext k
  cases k with
  | operation d => rfl
  | parameter p =>
    cases p with
    | center _ => rfl
    | localSlot i =>
      cases i with
      | zero => change q (j+0) = q j; rw [Nat.add_zero]
      | succ i =>
        have after : ¬i+1 < 1 := by omega
        simp [move,decode,localName,atUse,updateSlot,after,Yulang.I145.C697.Named.decode]

theorem escape_uses_the_fresh_formal_and_the_same_centers
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) :
    (useSaved first second f j).code.eval Common.model (decode v q) =
      fnValue (q j) (makeRecord first second (f.model v) (q j)) rowEmpty := by
  have E := closure_at_a_formal_has_the_expected_value_and_rows first second f v (atUse q j)
  have P : (atUse q j) 0 = q j := rfl
  rw [P] at E
  change ((stored first second f).code.rename (move 0 1 j)).eval Common.model (decode v q) = _
  rw [CompTerm.eval_rename]
  change (stored first second f).code.eval Common.model (fun k => decode v q (move 0 1 j k)) = _
  rw [decoder_after_freshening_from_zero]
  exact E

theorem each_fresh_application_reads_the_same_captured_field
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation) (j : Nat) (b : Base) :
    (usedResult first second f j b).code.eval Common.model (decode v q) =
      makeRecord first second (f.model v) (pure (.base b)) := by
  let c := (recordStep (bindingFields first second f)).code
  change ((c.rename (move 0 1 j)).subst (select (localName j) (.pure (.base b)))).eval Common.model (decode v q) = _
  rw [CompTerm.eval_subst,CompTerm.eval_rename]
  let lit : Computation := Yulang.I143.C679.LetEta.pure (.base b)
  have m := actual_open_two_fields_are_read_at_the_named_local first second f v (updateSlot q 0 lit)
  have z : updateSlot q 0 lit 0 = lit := rfl
  rw [z] at m
  rw [← m]
  apply code_eval_agrees
  intro k mem
  have named := record_body_has_only_one_formal_place (bindingFields first second f) k mem
  cases k with
  | operation a => rfl
  | parameter p =>
    cases p with
    | center i => rfl
    | localSlot i =>
      change i = 0 at named
      subst i
      simp [move,localName,select,decode,updateSlot] <;> rfl

theorem actual_escape_result_represents_the_full_named_model
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation) (b c : Base) :
    (resultingPair first second f b c).code.eval Common.model (decode v q) =
      predicted first second f v (q 1) b c := by
  have combine (p r : Step n) :
      (p.combine .pair r).code.eval Common.model (decode v q) =
        productComp (p.code.eval Common.model (decode v q)) (r.code.eval Common.model (decode v q)) :=
    Prod.ext rfl (eval_join _ _ _)
  rw [resultingPair,combine,combine,escape_uses_the_fresh_formal_and_the_same_centers,
    each_fresh_application_reads_the_same_captured_field,each_fresh_application_reads_the_same_captured_field]
  rfl

end Yulang.I146.C702.Records.Policy
