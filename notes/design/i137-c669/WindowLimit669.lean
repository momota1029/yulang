import WholeRelocation669

namespace Dots.I137.C669
open Dots.I137.C666 Dots.I137.C668 Dots.I137.C667.Mask

def contextTestBody : Bytes := "my x = (r).f (a)".toUTF8.data.toList
def cleanExample : Bytes := contextTestBody ++ [10]
def commentExample : Bytes := [47,42,10] ++ cleanExample

def atTerminal (raw : Bytes) : Option Bytes :=
  (TerminalWindow.window raw).map (fun (lo,hi) => originalSlice raw ⟨lo,hi⟩)

theorem exact_example_terminal_bytes :
    atTerminal cleanExample = some contextTestBody ∧
    atTerminal commentExample = some contextTestBody := by cbv

theorem genuine_context_split :
    (fullCall cleanExample).isSome = true ∧ (fullCall commentExample).isSome = false := by cbv

def windowVerdict (decideIsCall : Bytes → Bool) (raw : Bytes) : Bool :=
  (atTerminal raw).any decideIsCall

/-- No terminal-slice-only predicate can match even this restricted
source grammar on all files with a literal terminal line. The class of
deciders is arbitrary, independent of the old C651 algorithm. -/
theorem no_isolated_terminal_reader (decideIsCall : Bytes → Bool) :
    ¬ ∀ raw, (atTerminal raw).isSome = true →
      windowVerdict decideIsCall raw = (fullCall raw).isSome := by
  intro correct
  obtain ⟨good,bad⟩ := exact_example_terminal_bytes
  obtain ⟨yes,no⟩ := genuine_context_split
  have a := correct cleanExample (by simp [good])
  have b := correct commentExample (by simp [bad])
  simp only [windowVerdict,good,yes,Option.any] at a
  simp only [windowVerdict,bad,no,Option.any] at b
  rw [a] at b
  contradiction

def paddedExample : Bytes := [10,10,10] ++ cleanExample

def localView (raw : Bytes) : Option (Nat × Nat × Nat × Bytes) :=
  (TerminalWindow.window raw).map (fun (lo,hi) =>
    (raw.length,lo,hi,originalSlice raw ⟨lo,hi⟩))

theorem same_extent_and_window_still_split :
    localView paddedExample = localView commentExample ∧
    (localView paddedExample).isSome = true ∧ (localView commentExample).isSome = true ∧
    (fullCall paddedExample).isSome = true ∧ (fullCall commentExample).isSome = false := by cbv

/-- Supplying exact source length and absolute terminal coordinates does
not help a predicate that still cannot see earlier lexical state. -/
theorem no_terminal_window_reader_even_with_extents (judge : Nat × Nat × Nat × Bytes → Bool) :
    ¬ ∀ raw, (localView raw).isSome = true →
      (localView raw).any judge = (fullCall raw).isSome := by
  intro e
  obtain ⟨same,a,b,c,d⟩ := same_extent_and_window_still_split
  have left := e paddedExample a
  have right := e commentExample b
  rw [same,c,right,d] at left
  contradiction

#print axioms exact_example_terminal_bytes
#print axioms genuine_context_split
#print axioms no_isolated_terminal_reader
#print axioms same_extent_and_window_still_split
#print axioms no_terminal_window_reader_even_with_extents
end Dots.I137.C669
