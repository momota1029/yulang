import OrdinaryLine664

namespace Dots.I137.C665.DashMode
open OrdinaryLine664 I137Prefix661 I137Prefix663

/-- Choice already made by a pinned trivia caller. A generic physical
prefix has no authority to assume the expression-trivia setting. -/
structure Seen where
  sourceText : List Char
  rest : List Char
  deriving DecidableEq, Repr

def found (opener : Char) (body : List Char) : Seen :=
  ⟨opener::opener::(splitBody body).1,(splitBody body).2⟩

def scan (dash : Bool) : List Char → Option Seen
  | '/'::'/'::body => some (found '/' body)
  | '-'::'-'::body => if dash then some (found '-' body) else none
  | _ => none

theorem selects_slash_without_dash_permission (dash : Bool) (body : List Char) :
    scan dash ('/'::'/'::body) = some (found '/' body) := by
  cases dash <;> rfl

theorem selects_dash_only_when_enabled (dash : Bool) (body : List Char) :
    scan dash ('-'::'-'::body) = some (found '-' body) ↔ dash = true := by
  cases dash <;> simp [scan]

theorem retains_text_and_remainder (marker : Char) (body : List Char) :
    (found marker body).sourceText ++ (found marker body).rest =
      marker::marker::body := by
  simp [found, pieces_conserve_source]

def bytes (xs : List Char) : Nat := (String.ofList xs).utf8ByteSize

theorem widths_and_remaining_agree (body : List Char) :
    bytes (found '-' body).sourceText = bytes (found '/' body).sourceText ∧
      (found '-' body).rest = (found '/' body).rest := by
  constructor
  · simp [bytes,found,String.ofList_cons,String.utf8ByteSize_append]
    rfl
  · rfl

theorem after_selected_break (body : List Char) (c : Char) (tail stack : List Char)
    (clean : body.all (fun x => !isBreak x) = true) (brk : isBreak c = true)
    (fuel : Nat) :
    (found '-' (body ++ c::tail)).rest = c::tail ∧
    readScoped (body.length + 1 + fuel) ⟨.line,stack⟩ (body ++ c::tail) =
      readScoped fuel ⟨.code,stack⟩ tail := by
  obtain ⟨e,r⟩ := resumption_after_line_body body c tail stack clean brk fuel
  exact ⟨congrArg Prod.snd e,r⟩

/-- Normalized width is not normalized authoring. The emitted comment
text must still replay exactly the original marker. -/
theorem same_width_not_same_original_marker :
    bytes (found '-' "雪".toList).sourceText = bytes (found '/' "雪".toList).sourceText ∧
      (found '-' "雪".toList).sourceText ≠ (found '/' "雪".toList).sourceText := by
  exact ⟨(widths_and_remaining_agree _).1, by decide⟩

#print axioms selects_slash_without_dash_permission
#print axioms selects_dash_only_when_enabled
#print axioms retains_text_and_remainder
#print axioms widths_and_remaining_agree
#print axioms after_selected_break
#print axioms same_width_not_same_original_marker
end Dots.I137.C665.DashMode
