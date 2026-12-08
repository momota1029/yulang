import Yulang.I146RecordWidthVisitPolicyC702

/-! One ordinary let can return a polymorphic record-producing lambda
as a value and also use it twice. The non-local field may be any
closed symbolic family data expression, not just a literal. This
file determines the actual issued slots and output code; it is not
yet a declarative completeness theorem for escaping polymorphism. -/
namespace Yulang.I146.C702.Records.Policy

open Core.PresenceGeneration
open Inference (Base)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C702.Records.Open (Fields Field recordAst recordStep plain
  actual_formal_record_visit ordinary_open_record_grammar repaired_body_compiles_at_one_actual_formal)

variable {n : Nat} {table : Table n}

def bindingFields (first second : Nat) (f : Expr table) : Fields table :=
  [(first,.closed f),(second,.formal)]

def rhs (first second : Nat) (f : Expr table) : Resolved 1 :=
  .lam (recordAst (bindingFields first second f))

def useTwiceAndEscape (first second : Nat) (f : Expr table) (b c : Base) : Resolved 1 :=
  .letE (rhs first second f) (.pair (.var 0) (.pair (.app (.var 0) (.lit b)) (.app (.var 0) (.lit c))))

def stored (first second : Nat) (f : Expr table) : Step n := plain (bindingFields first second f)

def frameUsed (first second : Nat) (f : Expr table) (j : Nat) : Frame n :=
  ⟨localName j,[],false,(recordStep (bindingFields first second f)).code.rename (move 0 1 j)⟩

def useSaved (first second : Nat) (f : Expr table) (j : Nat) : Step n :=
  ((stored first second f).rename (move 0 1 j)).purify

def usedResult (first second : Nat) (f : Expr table) (j : Nat) (b : Base) : Step n :=
  let v := ((frameUsed first second f j).body).subst (select (localName j) (.pure (.base b)))
  ⟨⟨v.ty,join (useSaved first second f j).code.row v.row⟩,[],none⟩

theorem data_family_never_puts_any_slot_negatively_in_its_value
    (f : Expr table) (own : Name n → Bool) (fwd : Name n → Name n) :
    Parametric.valuesPositive own .pos (f.step.code.ty.rename fwd) = true := by
  induction f with
  | lit _ | emptyRecord | request _ _ _ => rfl
  | pair a b A B =>
    change (Parametric.valuesPositive own .pos (a.step.code.ty.rename fwd) &&
      Parametric.valuesPositive own .pos (b.step.code.ty.rename fwd)) = true
    simp only [A,B,Bool.and_self]
  | variant tag a A => exact A

theorem saved_width_record_has_positive_body (first second : Nat) (f : Expr table) (j : Nat) :
    Parametric.valuesPositive (fun k => decide (k = localName j)) .pos
        (frameUsed first second f j).body.ty = true := by
  change (Parametric.valuesPositive _ .pos (f.step.code.ty.rename (move 0 1 j)) && true) = true
  rw [data_family_never_puts_any_slot_negatively_in_its_value]
  rfl

theorem saved_binder_reads_its_existing_record_frame (first second : Nat) (f : Expr table) (b : Base) (j : Nat) :
    apply (useSaved first second f j) (.pure (.base b)) = some (usedResult first second f j b) := by
  change applyFrame (frameUsed first second f j) (useSaved first second f j) (.pure (.base b)) = _
  unfold applyFrame
  dsimp only
  rw [show (frameUsed first second f j).argName = localName j from rfl,
    saved_width_record_has_positive_body first second f j]
  rfl

theorem open_record_rhs_is_actually_saved (first second : Nat) (f : Expr table) :
    visitWith (s := 1) afterWidth table [] (rhs first second f) 0 = some (stored first second f,1) := by
  let xs := bindingFields first second f
  change (do
    let (inner,k) ← visitWith (s := 1) afterWidth table [.mono (.var (localName 0))] (recordAst xs) 1
    return ((← afterWidth (localName 0) inner),k)) = _
  rw [body_grammar_without_lambdas_is_independent_of_close _ _ _ (ordinary_open_record_grammar xs)]
  rw [actual_formal_record_visit]
  simp only [bind,Option.bind_some,Option.pure_def,repaired_body_compiles_at_one_actual_formal]
  rfl

theorem single_call_uses_its_actual_saved_frame (first second : Nat) (f : Expr table) (b : Base) (j : Nat) :
    visitWith (s := 1) afterWidth table [.poly (stored first second f) 0 1] (.app (.var 0) (.lit b)) j =
      some (usedResult first second f j b,j+1) := by
  change (do
    let formed ← apply (useSaved first second f j) (.pure (.base b))
    return (formed,j+1)) = _
  rw [saved_binder_reads_its_existing_record_frame]
  rfl

def resultingPair (first second : Nat) (f : Expr table) (b c : Base) : Step n :=
  (useSaved first second f 1).combine .pair
    ((usedResult first second f 2 b).combine .pair (usedResult first second f 3 c))

set_option maxHeartbeats 1800000 in
theorem one_actual_run_reads_the_value_and_two_distinct_applications
    (first second : Nat) (f : Expr table) (b c : Base) :
    visitWith (s := 1) afterWidth table [] (useTwiceAndEscape first second f b c) 0 =
      some (resultingPair first second f b c,4) ∧
    (resultingPair first second f b c).needs = [] := by
  refine ⟨?_,rfl⟩
  rw [useTwiceAndEscape,visitWith]
  simp only [bind,open_record_rhs_is_actually_saved,Option.bind_some]
  change (do
    let (x,j) ← visitWith (s := 1) afterWidth table [.poly (stored first second f) 0 1]
      (.pair (.var 0) (.pair (.app (.var 0) (.lit b)) (.app (.var 0) (.lit c)))) 1
    return ({x with needs := x.needs},j)) = _
  rw [visitWith]
  simp only [bind]
  rw [show visitWith (s := 1) afterWidth table [.poly (stored first second f) 0 1] (.var 0) 1 =
    some (useSaved first second f 1,2) from rfl,Option.bind_some,visitWith]
  simp only [bind,single_call_uses_its_actual_saved_frame,Option.bind_some,Option.pure_def]
  rfl

theorem three_real_uses_preserve_distinct_formal_names (first second : Nat) (f : Expr table) :
    (frameUsed first second f 1).argName ≠ (frameUsed first second f 2).argName ∧
      (frameUsed first second f 1).argName ≠ (frameUsed first second f 3).argName ∧
      (frameUsed first second f 2).argName ≠ (frameUsed first second f 3).argName := by
  exact ⟨by simp [frameUsed,localName],by simp [frameUsed,localName],by simp [frameUsed,localName]⟩

end Yulang.I146.C702.Records.Policy
