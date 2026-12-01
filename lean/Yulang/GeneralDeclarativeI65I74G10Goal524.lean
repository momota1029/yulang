import Yulang.GeneralDeclarativeI65I74G09OriginalSourceTape522

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply522)
open CandidateTape485 (OriginalRosterCell485 PreElection485 visible485)
open MergedAmbiguity522 (Assessment522 G09OriginalReader522)
open GeneralDeclarations (Declaration)
open GeneralDeclarativePriority321 (RootRecurs)

/-- A failed read is not any one of these three marks. -/
inductive Mark524 where
  | matched | incompatible | deferred
  deriving DecidableEq, Repr

structure Seat524 where
  visible : Nat
  raw : Nat
  id : Nat
  deriving DecidableEq, Repr

structure MarkedSeat524 where
  seat : Seat524
  mark : Mark524
  deriving DecidableEq, Repr

/-- Tag judgment on actual positive source evidence, not on the absence
of a successful search. An ordinary clash must already be guarded. -/
inductive SourceMark524 {p : FullProblem} {s : SourceLedger502 p} {i raw : Nat} {d : Declaration} :
    Assessment522 s i raw d → Mark524 → Prop where
  | original (a) : SourceMark524 (.originalMatch a) .matched
  | grouped (a) : SourceMark524 (.groupedMatch a) .matched
  | rigid (a) : SourceMark524 (.rigidMiss a) .incompatible
  | guarded (a) : SourceMark524 (.guardedMiss a) .incompatible
  | waiting (a) : SourceMark524 (.waiting a) .deferred

/-- Independent ordered judgment: every seat has typed evidence read
from that exact original position. Neither a presented report nor a
gate is used to fill an absent or unrecognized seat. -/
inductive OriginalMarks524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) : Nat → List Declaration → List MarkedSeat524 → Prop where
  | nil {i} : OriginalMarks524 read i [] []
  | cons {i raw d ds a mark rest} (seat : OriginalRosterCell485 p i (raw,d))
      (seen : read i raw d seat = some a) (actual : SourceMark524 a mark)
      (later : OriginalMarks524 read (i+1) ds rest) :
      OriginalMarks524 read i (d::ds) (⟨⟨i,raw,d.id⟩,mark⟩ :: rest)

def ExactG10Winner524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (selected : Seat524) : Prop :=
  ∃ marks, OriginalMarks524 read 0 (visible485 p) marks ∧
    ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
    gate = some (.allSafe (marks.map (·.seat.raw))) ∧
    (∀ row ∈ marks, row.mark ≠ .deferred) ∧
    (marks.filter (·.mark == .matched)).map (·.seat) = [selected]

/-- Fixed G10 statement on the supplied typed input lanes. This does
not assert a total producer for arbitrary Yulang syntax or materialize
the winning body. Election here selects a unique physical head seat,
not a new duplicate-import policy or language error. -/
def G10Goal : Prop :=
  SourceSupply522 →
  ∀ (p : FullProblem) (s : SourceLedger502 p) (read : G09OriginalReader522 s),
    ∃ (check : List MarkedSeat524 → Bool) (elect : Option PreElection485 → Option Seat524),
      (∀ marks, check marks = true ↔ OriginalMarks524 read 0 (visible485 p) marks) ∧
      (∀ gate selected, elect gate = some selected ↔ ExactG10Winner524 read gate selected)

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
