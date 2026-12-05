import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Noninterference654
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open I125Upper643

set_option maxRecDepth 14000
set_option cbv.maxSteps 3000000
set_option maxHeartbeats 14000000
attribute [local cbv_eval] String.contains_char_eq

namespace C654UpperFrontSlice

structure RawRowTerminal where
  binding : String
  receiver : String
  method : String
  arg : String
  deriving DecidableEq, Repr

def RawRowTerminal.prefix (t : RawRowTerminal) : String :=
  "my " ++ t.binding ++ " = (" ++ t.receiver ++ ")." ++ t.method ++ " ("

def RawRowTerminal.emit (t : RawRowTerminal) : String :=
  t.prefix ++ (t.arg ++ ")")

/-- Lexical only: recover the original row argument without either
pretending it was a legacy WrittenArg or interpreting the receiver. -/
def rawParts (s : String) : Option RawRowTerminal := do
  let (binding,tail) ← splitFirst (← unframe s "my " ")") " = ("
  let (receiver,tail) ← splitFirst tail ")."
  let (method,arg) ← splitFirst tail " ("
  return ⟨← ident binding,receiver,← ident method,← ident arg⟩

def framedTerminal (s : String) : Option RawRowTerminal :=
  (rawParts s).filter (fun t => t.emit == s)

theorem framed_terminal_keeps_original_arg (s : String) (t : RawRowTerminal)
    (read : framedTerminal s = some t) :
    s.toUTF8.extract t.prefix.utf8ByteSize (t.prefix.utf8ByteSize+t.arg.utf8ByteSize) =
      t.arg.toUTF8 := by
  have render : t.emit = s := by
    have entered := (Option.filter_eq_some_iff.mp read).2
    exact beq_iff_eq.mp entered
  rw [← render]
  change (t.prefix ++ (t.arg ++ ")")).toByteArray.extract
    t.prefix.toByteArray.size (t.prefix.toByteArray.size+t.arg.toByteArray.size) = t.arg.toByteArray
  rw [String.toByteArray_append (s := t.prefix),String.toByteArray_append (s := t.arg)]
  exact (ByteArray.extract_append_size_add (a := t.prefix.toByteArray) (i := 0)).trans
    (ByteArray.extract_append_eq_left rfl)

def fieldLine := "my a = ({view: \\z -> \"field が先\"}).view (packet)"
def nominalLine := "my a = (upperbox { tag: rose::one }).view (packet)"

def probe (line : String) : Bool :=
  match framedTerminal line with
  | none => false
  | some t => (readCall line).isNone && (readCallLine line).isNone &&
    t.method == "view" && t.arg == "packet" &&
    ((readField t.receiver).isSome || (readNom t.receiver).isSome)

def originalUpperRowControl : Bool :=
  probe fieldLine && probe nominalLine

def runProbe : IO Unit := do
  if originalUpperRowControl then IO.println "PASS both original upper envelopes with row-bound suffix"
  else throw (IO.userError "upper row-bound frontier")

#print axioms framed_terminal_keeps_original_arg


end C654UpperFrontSlice

def main : IO Unit := C654UpperFrontSlice.runProbe
