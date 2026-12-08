import Yulang.I146CapturedRecordModelsC703

/-! Real source allocation and traversal for the nested capture.
The saved record frame owns an interval including transient slots
used by captured calls. Every use freshens that interval as before.
Only the genuine record formal survives in the public value. -/
namespace Yulang.I146.C703.Capture

open Inference (Base)
open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Parametric (valuesPositive)
open Yulang.I146.C702.Records (afterWidth plainClosure afterWidth_reconstructs_exactly_the_unrestricted_formal)
open Yulang.I146.C702.Records.Policy (visitWith data_family_never_puts_any_slot_negatively_in_its_value)
open Yulang.I146.C702.Records.Policy.Trees (ast count)
open Yulang.I146.C702.Records.UseModel (Tree)

variable {n : Nat} {table : Table n}

def rawFormal : Code n := .var (localName 1)

def span (fs : Spine table) : Nat := 1+tickets fs

def closure (fs : Spine table) : Step n := plainClosure (localName 1) (step rawFormal fs)

def recordSaved (fs : Spine table) : Saved n := .poly (closure fs) 1 (1+span fs)

def relocate (fs : Spine table) (next : Nat) : Name n → Name n := move 1 (1+span fs) next

def usedFrame (fs : Spine table) (j : Nat) : Frame n :=
  ⟨localName j,[],false,(step rawFormal fs).code.rename (relocate fs j)⟩

def useRecord (fs : Spine table) (j : Nat) : Step n :=
  ((closure fs).rename (relocate fs j)).purify

def useCall (fs : Spine table) (j : Nat) (hot : Base) : Step n :=
  let output := (usedFrame fs j).body.subst (select (localName j) (.pure (.base hot)))
  ⟨⟨output.ty,join (useRecord fs j).code.row output.row⟩,[],none⟩

theorem captured_record_rhs_is_saved_with_all_of_its_issued_slots
    (fs : Spine table) (known : OneCaptured fs) :
    visitWith afterWidth table [savedIdentity 0] (Lambda fs) 1 = some (closure fs,1+span fs) := by
  change (do
    let (rec,k) ← visitWith afterWidth table [.mono rawFormal,savedIdentity 0] (source fs) 2
    let r ← afterWidth (localName 1) rec
    return (r,k)) = _
  have static (j : Nat) (re : j ∈ readNames fs) : SavedAt [.mono (rawFormal (n := n)),savedIdentity 0] j := by
    obtain rfl := known j re
    exact ⟨0,rfl⟩
  rw [actual_captured_record_discharge_keeps_each_id_read_in_the_counter fs _ _ 2 rfl static]
  simp only [bind,Option.bind_some,
    afterWidth_reconstructs_exactly_the_unrestricted_formal _ _ (every_record_width_constraint_is_safe fs rawFormal),
    Option.pure_def,closure,span,← Nat.add_assoc]

theorem relocating_a_saved_record_moves_its_only_surviving_formal
    (fs : Spine table) (j : Nat) : relocate fs j (localName 1) = localName j := by
  have within : 1 < 1+span fs := by unfold span; omega
  simp [relocate,move,localName,within]

theorem actual_read_of_the_saved_closure_advances_by_its_original_span
    (fs : Spine table) (j : Nat) :
    use (recordSaved fs) j = (useRecord fs j,j+span fs) := by
  simp only [recordSaved,use,useRecord,relocate]
  have short : 1 + span fs - 1 = span fs := by omega
  rw [short]

theorem used_record_still_has_its_frame (fs : Spine table) (j : Nat) :
    (useRecord fs j).frame = some (usedFrame fs j) := by
  simp only [useRecord,closure,usedFrame,plainClosure,Step.rename,Step.purify,Option.map_some,Frame.rename,
    List.map_nil,relocating_a_saved_record_moves_its_only_surviving_formal]

theorem passing_the_actual_formal_through_an_identity_does_not_change_its_variance
    (f : Field table) (own : Name n → Bool) (fwd : Name n → Name n) :
    valuesPositive own .pos ((f.step rawFormal).code.ty.rename fwd) = true := by
  induction f with
  | formal => rfl
  | data e => exact data_family_never_puts_any_slot_negatively_in_its_value e own fwd
  | via _ _ A => exact A
  | pair a b A B =>
    change (valuesPositive own .pos ((a.step rawFormal).code.ty.rename fwd) &&
      valuesPositive own .pos ((b.step rawFormal).code.ty.rename fwd)) = true
    rw [A,B]
    rfl
  | variant _ _ A => exact A

theorem saved_captured_body_is_positive_in_its_formal
    (fs : Spine table) (own : Name n → Bool) (fwd : Name n → Name n) :
    valuesPositive own .pos ((step rawFormal fs).code.ty.rename fwd) = true := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    change (valuesPositive own .pos ((p.2.step rawFormal).code.ty.rename fwd) &&
      valuesPositive own .pos ((step rawFormal ps).code.ty.rename fwd)) = true
    rw [passing_the_actual_formal_through_an_identity_does_not_change_its_variance,ih]
    rfl

theorem captured_record_is_substituted_at_the_actual_call
    (fs : Spine table) (j : Nat) (hot : Base) :
    apply (useRecord fs j) (.pure (.base hot)) = some (useCall fs j hot) := by
  unfold apply
  rw [used_record_still_has_its_frame]
  unfold applyFrame
  dsimp only
  have passed : valuesPositive (fun k => decide (k = (usedFrame fs j).argName)) .pos
      (usedFrame fs j).body.ty = true :=
    saved_captured_body_is_positive_in_its_formal fs _ (relocate fs j)
  rw [passed]
  rfl

def actual (fs : Spine table) (j : Nat) : Tree → Step n
  | .value => useRecord fs j
  | .call b => useCall fs j b
  | .pair l r =>
    (actual fs j l).combine .pair (actual fs (j+(span fs)*count l) r)

theorem record_use_visitor_keeps_the_real_allocation_order
    (fs : Spine table) (t : Tree) (j : Nat) :
    visitWith afterWidth table [recordSaved fs,savedIdentity 0] (ast t) j =
      some (actual fs j t,j+(span fs)*count t) := by
  have vr (i : Nat) :
      visitWith (s := 1) afterWidth table [recordSaved fs,savedIdentity 0] (.var 0) i =
        some (useRecord fs i,i+span fs) := by
    change some (use (recordSaved fs) i) = _
    rw [actual_read_of_the_saved_closure_advances_by_its_original_span]
  induction t generalizing j with
  | value => simpa only [ast,count,Nat.mul_one,actual] using vr j
  | call b =>
    rw [ast,visitWith]
    simp only [bind]
    rw [vr]
    simp only [Option.bind_some,visitWith,Option.pure_def,
      captured_record_is_substituted_at_the_actual_call,actual,count,Nat.mul_one]
  | pair l r L R =>
    rw [ast,visitWith]
    simp only [bind,L,Option.bind_some,R,Option.pure_def,actual,count,Nat.mul_add,Nat.add_assoc]

theorem no_captured_use_tree_leaves_a_new_unresolved_condition
    (fs : Spine table) (t : Tree) (j : Nat) : (actual fs j t).needs = [] := by
  induction t generalizing j with
  | value | call _ => rfl
  | pair l r L R =>
    change (actual fs j l).needs ++ (actual fs (j+span fs*count l) r).needs = []
    rw [L,R]
    rfl

theorem actual_nested_let_uses_only_the_computed_artifacts
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) :
    visitWith afterWidth table [] (program fs t) 0 =
      some (actual fs (1+span fs) t,(1+span fs)+(span fs)*count t) := by
  rw [program,visitWith]
  simp only [bind,actual_identity_definition_allocates_its_own_formal,Option.bind_some]
  change (do
    let (inner,next) ← visitWith afterWidth table [savedIdentity 0] (.letE (Lambda fs) (ast t)) 1
    return ({inner with needs := inner.needs},next)) = _
  rw [visitWith]
  simp only [bind,captured_record_rhs_is_saved_with_all_of_its_issued_slots fs known,Option.bind_some]
  change (do
    let (inner,next) ← (visitWith afterWidth table [recordSaved fs,savedIdentity 0] (ast t) (1+span fs)).bind
      (fun (b,j) => some ({b with needs := b.needs},j))
    return ({inner with needs := inner.needs},next)) = _
  rw [record_use_visitor_keeps_the_real_allocation_order]
  rfl

end Yulang.I146.C703.Capture
