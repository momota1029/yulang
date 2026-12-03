import Yulang.GeneralDeclarativeI65I74SurfaceA2S1File596

/-! Framing based on actual source characters only, independent of statement
reconstruction or CST ownership receipts. A single internal LF is retained,
two LFs separate owners, and a final single LF closes the source. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA1Goal570 (Span)

abbrev Chars := List Char

inductive Delimiter where
  | eof
  | more (tail : Chars)
  deriving DecidableEq, Repr

def Delimiter.spelling : Delimiter → Chars
  | .eof => ['\n']
  | .more tail => '\n' :: '\n' :: tail

/-- Each known canonical statement is a concatenation of non-LF characters
and pairs LF/non-LF. In particular it does not end on an LF. -/
inductive Interior : Chars → Prop
  | empty : Interior []
  | atom {c cs} : c ≠ '\n' → Interior cs → Interior (c::cs)
  | line {c cs} : c ≠ '\n' → Interior cs → Interior ('\n'::c::cs)

def takeFrame : Chars → Option (Chars × Delimiter)
  | [] => none
  | c::cs =>
      if c = '\n' then
        match cs with
        | [] => some ([], .eof)
        | d::ds =>
            if d = '\n' then some ([], .more ds)
            else (takeFrame ds).map fun (w,stop) => (c::d::w,stop)
      else (takeFrame cs).map fun (w,stop) => (c::w,stop)

def scanFrames : Nat → Chars → Option (List Chars)
  | 0, _ => none
  | fuel+1, input => do
    let (w,stop) ← takeFrame input
    if w.isEmpty then none
    else match stop with
      | .eof => some [w]
      | .more tail => (scanFrames fuel tail).map (w :: ·)

def frameStrings (s : String) : Option (List String) :=
  if s.toList = ['\n'] then some []
  else (scanFrames (s.toList.length+1) s.toList).map (List.map String.ofList)

structure Frame where
  span : Span
  raw : String
  deriving DecidableEq, Repr

def placeFrames : Nat → List String → List Frame
  | _, [] => []
  | i, s :: cs =>
    let j := i + s.utf8ByteSize
    ⟨⟨i,j⟩,s⟩ :: placeFrames (j+2) cs

def frameOriginal (b : ByteArray) : Option (List Frame) := do
  let s ← String.fromUTF8? b
  let chunks ← frameStrings s
  return placeFrames 0 chunks

theorem takeFrame_delimiter (d : Delimiter) : takeFrame d.spelling = some ([],d) := by
  cases d <;> simp [Delimiter.spelling,takeFrame]

theorem takeFrame_owned {w : Chars} (h : Interior w) (d : Delimiter) :
    takeFrame (w ++ d.spelling) = some (w,d) := by
  induction h with
  | empty => exact takeFrame_delimiter d
  | atom h _ ih =>
    rw [List.cons_append,takeFrame.eq_def]
    simp [h,ih]
  | line h _ ih =>
    simp only [List.cons_append]
    rw [takeFrame.eq_def]
    simp [h,ih]

theorem interior_append {a b : Chars} (ha : Interior a) (hb : Interior b) :
    Interior (a++b) := by
  induction ha with
  | empty => exact hb
  | atom h _ ih => exact Interior.atom h ih
  | line h _ ih => exact Interior.line h ih

theorem interior_no_lf (cs : Chars) (h : ∀ c ∈ cs, c ≠ '\n') : Interior cs := by
  induction cs with
  | nil => exact Interior.empty
  | cons c cs ih =>
    exact Interior.atom (h c (by simp)) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
