import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Static650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

inductive Pilot650 where
  | staticRejected (faults : List MethodFault)
  | resolved (answer : Pilot648)
  deriving DecidableEq, Repr

def runPilot650 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let faults ← readMethodFaults files q
  match faults with
  | [] => (runPilot648 files q).map Pilot650.resolved
  | d :: ds => some (.staticRejected (d :: ds))

def checkPilot650 (files : List OriginalFile) (q : OriginalOccurrence) (o : Pilot650) : Bool :=
  decide (runPilot650 files q = some o)

/-- The same authored clean fragment as C649. Its static and source
premises are on the projected visible program, not on a successful call. -/
def CleanSourceWritten (p : PackedEntry) : Prop :=
  StaticScopeWritten p ∧ ∃ src, SourceWritten645 p.emit.toUTF8 p.blocks.length src

/-- Independent source result. Diagnostics belong to loaded declarations
and name their original tokens; a resolved result also obeys the old
visible-source semantics and has no static method fault. Order of a
diagnostic packet is canonical on the executable side. -/
def ResultWritten650 (files : List OriginalFile) (q : OriginalOccurrence) : Pilot650 → Prop
  | .staticRejected ds =>
    ∃ p s, StaticWritten files q p s ∧ ds ≠ [] ∧
      (∀ d, d ∈ ds ↔ MethodFaultWritten s d) ∧
      ∀ d ∈ ds, FaultWindowsWritten files d
  | .resolved out =>
    ∃ p s src r w, StaticWritten files q p s ∧
      (∀ d, ¬ MethodFaultWritten s d) ∧ StaticScopeWritten p ∧
      SourceWritten645 p.emit.toUTF8 p.blocks.length src ∧
      AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w ∧
      TracedAnswerWritten files p r w out

/-- I-133/I-135, direct same-band source fragment: the authored domain is
the retained C649 clean fragment plus original lexical bundles with
static method faults. Fault presence is an independently derived result,
not evidence supplied by a caller. No visibility, role assignment, error
packet, election, K2 or physical wire is input. Forward produces an
exact checked result; reverse accounts for every accepted claim. The
readers do not inspect declarations outside the entry's direct load tree. -/
def ScopedLoadedMethodStaticI133650 : Prop :=
  ∀ files q,
    (∀ p s, StaticWritten files q p s →
      ((CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d) ↔
        ∃ o, ResultWritten650 files q o ∧ checkPilot650 files q o = true)) ∧
    (∀ o, checkPilot650 files q o = true → ResultWritten650 files q o)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
