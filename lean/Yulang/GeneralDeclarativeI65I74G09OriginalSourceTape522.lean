import Yulang.GeneralDeclarativeI65I74G09ExactDiagnostic522

set_option maxHeartbeats 38000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open CandidateTape485

abbrev G09OriginalReader522 {p : FullProblem} (s : SourceLedger502 p) :=
  (i raw : Nat) → (d : Declaration) → OriginalRosterCell485 p i (raw,d) → Option (Assessment522 s i raw d)

def readG09OriginalRoster522 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) :
    (i : Nat) → (ds : List Declaration) → Option (G09Roster522 s i ds)
  | _,[] => some .nil
  | i,d::ds => do
    let (raw,_) ← rosterCell485 p i
    if found : rosterCell485 p i = some (raw,d) then
      let seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp found
      let a ← read i raw d seat
      let tail ← readG09OriginalRoster522 read (i+1) ds
      some (.cons seat a tail)
    else none

inductive EveryOriginalG09CellRead522 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) : {i : Nat} → {ds : List Declaration} → G09Roster522 s i ds → Prop where
  | nil : EveryOriginalG09CellRead522 read .nil
  | cons {i raw d ds} {seat : OriginalRosterCell485 p i (raw,d)}
      {a : Assessment522 s i raw d} {tail : G09Roster522 s (i+1) ds}
      (seen : read i raw d seat = some a) (rest : EveryOriginalG09CellRead522 read tail) :
      EveryOriginalG09CellRead522 read (.cons seat a tail)

theorem independently_read_original_assessments_replay_the_same_whole_candidate_list_in_order522
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    {i ds} (t : G09Roster522 s i ds) (h : EveryOriginalG09CellRead522 read t) :
    readG09OriginalRoster522 read i ds = some t := by
  induction h with
  | nil => rfl
  | @cons i raw d ds seat a tail seen _ ih =>
    have located := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
    simp [readG09OriginalRoster522,located,seen,ih]

theorem an_accepted_original_g09_tape_used_each_actual_slot_without_filling_any_missing_assessment522
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    {i ds} (t : G09Roster522 s i ds)
    (got : readG09OriginalRoster522 read i ds = some t) : EveryOriginalG09CellRead522 read t := by
  induction ds generalizing i with
  | nil =>
    have eq : t = .nil := Option.some.inj got.symm
    cases eq
    exact .nil
  | cons d ds ih =>
    unfold readG09OriginalRoster522 at got
    cases rawAt : rosterCell485 p i with
    | none => simp [rawAt] at got
    | some pair =>
      obtain ⟨raw,original⟩ := pair
      simp only [rawAt,bind,Option.bind] at got
      split at got
      · rename_i found
        let seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (rawAt.trans found)
        cases h : read i raw d seat with
        | none => simp [h] at got
        | some a =>
          cases tail : readG09OriginalRoster522 read (i+1) ds with
          | none => simp [h,tail] at got
          | some rest =>
            have eq : G09Roster522.cons seat a rest = t := Option.some.inj (by simpa [seat,h,tail] using got)
            cases eq
            exact .cons h (ih rest tail)
      · contradiction

/-- A guarded residual request or an ordinary typed assessment can be
carried over unchanged. This is a conversion of an exact source, not
an automatic retry or inference from an incompatible Bool. -/
def G09Roster522.ofGuarded520 {p : FullProblem} {s : SourceLedger502 p} {i ds} :
    WholeMerge517.GuardedG08Roster520 s (WholeMerge517.PlainSourceRows518 s) i ds → G09Roster522 s i ds
  | .nil => .nil
  | .cons seat (.unchanged (.matched a)) tail => .cons seat (.originalMatch a) (ofGuarded520 tail)
  | .cons seat (.unchanged (.incompatible a)) tail => .cons seat (.rigidMiss a) (ofGuarded520 tail)
  | .cons seat (.unchanged (.waiting a)) tail => .cons seat (.waiting a) (ofGuarded520 tail)
  | .cons seat (.guarded a) tail => .cons seat (.guardedMiss a) (ofGuarded520 tail)

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
