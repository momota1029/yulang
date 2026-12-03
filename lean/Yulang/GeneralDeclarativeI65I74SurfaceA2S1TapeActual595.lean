import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Tape595
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1RawCst595

/-! Apply the independently keyed whole-file verifier to the actual
parser rows. Swapping two valid original rows isn't a valid ordered
file tape, and replacing a raw where RHS by its trim is rejected. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.TapeActual

open SurfaceA2Goal594 (File SyntaxScope)
open SurfaceA1Goal570 (Span)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Actual
open Cst RawCst
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem real_trimmed_tape_passes_file_check {e : (String × File) × List Mark}
    (h : e ∈ cstFixtures) : checkTape e.1.2 e.2 = true := by
  obtain ⟨eq,hit⟩ := cst_fixture_is_complete h
  exact (whole_tape_check_iff_exact_order (fixture_keeps_syntax_scope hit)).mpr eq

theorem zip_with_map {α β : Type} (f : α → β) (xs : List α) :
    xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.zip_cons_cons,ih]

theorem real_raw_tape_passes_file_check
    {e : ((String × File) × List Mark) × List Span}
    (h : e ∈ rawFixtures) :
    checkRawTape e.1.1.2 (e.1.2.zip e.2) = true := by
  obtain ⟨cert,raws⟩ := raw_table_is_complete h
  obtain ⟨orig,scope⟩ := cst_fixture_is_complete cert
  apply (raw_tape_check_iff_exact_value_and_order (fixture_keeps_syntax_scope scope)).mpr
  rw [raws,orig,zip_with_map]
  rfl

def swapPrefix (xs : List Mark) : List Mark :=
  match xs with | a :: b :: rest => b :: a :: rest | _ => xs

def repeatHead (xs : List Mark) : List Mark :=
  match xs with | [] => [] | a :: _ => a :: xs

theorem parser_tape_can_be_valid_locally_but_not_in_swapped_order :
    (∀ m ∈ swapPrefix rustDuplicate, SourceOrigin duplicateParent m) ∧
    checkTape duplicateParent (swapPrefix rustDuplicate) = false := by
  have swaps : ∀ {xs : List Mark} {m : Mark}, m ∈ swapPrefix xs → m ∈ xs := by
    intro xs m h
    cases xs with
    | nil => exact h
    | cons x rest =>
      cases rest with
      | nil => exact h
      | cons y rs =>
        simp only [swapPrefix,List.mem_cons] at h ⊢
        exact h.elim (fun yy => Or.inr (.inl yy)) (fun hr => hr.elim Or.inl (fun z => .inr (.inr z)))
  refine ⟨?_,?_⟩
  · intro m hm
    have p := swaps hm
    rw [rust_Duplicate_exact] at p
    exact (emit_origins_membership_iff duplicateParent m).mp p
  · unfold checkTape
    have bad : decide ((swapPrefix rustDuplicate).map Mark.key = keyOrder duplicateParent) = false := by decide
    rw [bad]
    rfl

theorem missing_and_duplicated_origins_fail_file_check :
    checkTape duplicateParent rustDuplicate.tail = false ∧
    checkTape duplicateParent (repeatHead rustDuplicate) = false := by
  have missing : decide (rustDuplicate.tail.map Mark.key = keyOrder duplicateParent) = false := by decide
  have repeated : decide ((repeatHead rustDuplicate).map Mark.key = keyOrder duplicateParent) = false := by decide
  simp only [checkTape,missing,repeated,Bool.false_and,and_self]

def stripUnicodeWhere (p : Mark × Span) : Mark × Span :=
  if p.1.owner = 7 ∧ p.1.site = .whereRhs then (p.1,p.1.span) else p

theorem strip_does_not_change_the_authored_key (p : Mark × Span) :
    (stripUnicodeWhere p).1 = p.1 := by
  unfold stripUnicodeWhere
  split <;> rfl

theorem dropping_real_trivia_fails_raw_tape_but_not_the_authored_origin :
    let changed := (rustUnicode.zip rawUnicode).map stripUnicodeWhere
    checkTape withUnicode (changed.map Prod.fst) = true ∧
    checkRawTape withUnicode changed = false := by
  dsimp only
  have same : ((rustUnicode.zip rawUnicode).map stripUnicodeWhere).map Prod.fst = rustUnicode := by
    have hs : Prod.fst ∘ stripUnicodeWhere = (Prod.fst : Mark × Span → Mark) := by
      funext p; exact strip_does_not_change_the_authored_key p
    rw [List.map_map,hs,rust_raw_Unicode_exact,zip_with_map]
    simp [List.map_map,Function.comp_def]
  have yes : checkTape withUnicode rustUnicode = true :=
    (whole_tape_check_iff_exact_order unicode_control_scoped).mpr rust_Unicode_exact
  refine ⟨by rw [same]; exact yes,?_⟩
  unfold checkRawTape
  rw [same,yes]
  decide

theorem real_raw_tape_passes_original_file_gate
    {e : ((String × File) × List Mark) × List Span}
    (h : e ∈ rawFixtures) :
    checkS1Original e.1.1.2 (e.1.2.zip e.2) = true := by
  have scope := fixture_keeps_syntax_scope
    (cst_fixture_is_complete (raw_table_is_complete h).1).2
  exact Bool.and_eq_true_iff.mpr ⟨scope,real_raw_tape_passes_file_check h⟩

open SurfaceA2Goal594.Actual (positive rows seedCall)

def sameWidthChangedOriginal : File :=
  {positive with text :=
    (SurfaceA2Goal594.fileOf
      (rows (.outVar "r") (.outVar "r") {seedCall with binding := "resulT"})).text}

/-- Editing one unrelated character at the final call doesn't authorize
the old original-file receipt, even if all tracked field spans survive. -/
theorem same_width_file_edit_invalidates_old_original_gate :
    sameWidthChangedOriginal.text.utf8ByteSize = positive.text.utf8ByteSize ∧
    checkS1Original sameWidthChangedOriginal (rustSeed.zip rawSeed) = false := by
  have changeScope : SurfaceA2Goal594.scopeCheck sameWidthChangedOriginal = false := by decide
  refine ⟨by decide,?_⟩
  unfold checkS1Original
  rw [changeScope]
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.TapeActual
