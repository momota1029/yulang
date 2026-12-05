import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Syntax651

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open I125Upper643

def occurrenceGuard (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any (fun p => readOccurrence files p.call)

/-- The old checked answer is unchanged. The old diagnostic is returned
only when the original terminal occurrence also has written call syntax. -/
def runPilot651 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let out ← runPilot650 files q
  match out with
  | .resolved _ => some out
  | .staticRejected _ => if occurrenceGuard files q then some out else none

def checkPilot651 (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650) : Bool :=
  decide (runPilot651 files q = some out)

/-- The first conjunct checks the loaded static blocks, including supported
private child impls. Only the second reads the projected visible source. -/
def CleanSourceWritten651 (p : PackedEntry) : Prop :=
  StaticScopeWritten p ∧ ∃ src, SourceWritten645 p.emit.toUTF8 p.blocks.length src

def ResultWritten651 (files : List OriginalFile) (q : OriginalOccurrence) : Pilot650 → Prop
  | .staticRejected ds =>
    ∃ p s, StaticWritten files q p s ∧ OccurrenceWritten files p.call ∧ ds ≠ [] ∧
      (∀ d, d ∈ ds ↔ MethodFaultWritten s d) ∧
      ∀ d ∈ ds, FaultWindowsWritten files d
  | .resolved out => ResultWritten650 files q (.resolved out)

/-- No authored occurrence evidence is supplied as a theorem premise.
The written-call condition belongs to the diagnostic case of the domain
and the result; checking it does not require dispatch to succeed. -/
def ScopedDiagnosticOccurrenceI136651 : Prop :=
  ∀ files q,
    (∀ p s, StaticWritten files q p s →
      (((CleanSourceWritten651 p ∧ ∀ d, ¬ MethodFaultWritten s d) ∨
         (OccurrenceWritten files p.call ∧ ∃ d, MethodFaultWritten s d)) ↔
        ∃ out, ResultWritten651 files q out ∧ checkPilot651 files q out = true)) ∧
    (∀ out, checkPilot651 files q out = true → ResultWritten651 files q out)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
