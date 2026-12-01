import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G08PlainRootWhereReport518

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open CandidateTape485
open GeneralDeclarations (Declaration)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65 (frameWhereKids400)

structure OriginalPlainBody524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (chosen : Seat524) where
  raw : Nat
  decl : Declaration
  original : OriginalRosterCell485 p chosen.visible (raw,decl)
  identifies : raw = chosen.raw ∧ decl.id = chosen.id
  source : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) raw decl
  seen : read chosen.visible raw decl original = some (.originalMatch (.wholePlain source))
  body : LiteralG08Body518 p.old.state p.old.root
  bodyRead : readLiteralG08Body518 source.frame source.ready.identified = some body

def readPlainBodyAtSeat524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (chosen : Seat524) : Option (OriginalPlainBody524 read chosen) :=
  match stored : rosterCell485 p chosen.visible with
  | none => none
  | some (raw,d) =>
    if same : raw = chosen.raw ∧ d.id = chosen.id then
      let old := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp stored
      match seen : read chosen.visible raw d old with
      | some (.originalMatch (.wholePlain source)) =>
        match done : readLiteralG08Body518 source.frame source.ready.identified with
        | some body => some ⟨raw,d,old,same,source,seen,body,done⟩
        | none => none
      | _ => none
    else none

theorem precise_plain_body_replays_at_its_original_elected_seat524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (b : OriginalPlainBody524 read chosen) : readPlainBodyAtSeat524 read chosen = some b := by
  rcases b with ⟨raw,d,seat,same,source,seen,body,written⟩
  have hit := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
  unfold readPlainBodyAtSeat524
  split
  · rename_i miss
    rw [hit] at miss
    cases miss
  · rename_i other otherDecl actual
    cases Option.some.inj (actual.symm.trans hit)
    rw [dite_eq_left same]
    dsimp only
    split
    · rename_i alt h
      cases Option.some.inj (h.symm.trans seen)
      split
      · rename_i otherBody known
        cases Option.some.inj (known.symm.trans written)
        rfl
      · rename_i fail
        rw [written] at fail
        cases fail
    · rename_i wrong
      exact (wrong source seen).elim

def readSignedG10PlainBody524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option ((chosen : Seat524) × OriginalPlainBody524 read chosen) := do
  let chosen ← signedOriginalSeat524 read gd pos rel coords permit receipt
  let exactBody ← readPlainBodyAtSeat524 read chosen
  pure ⟨chosen,exactBody⟩

theorem the_g10_plain_body_does_not_replace_the_authored_frame_or_child_addresses524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (a : OriginalPlainBody524 read chosen) :
    a.body.frame = a.source.frame ∧ a.body.frame.ordinal = chosen.raw ∧ a.body.frame.decl = a.decl ∧
    a.body.kids = frameWhereKids400 a.source.frame := by
  have h := the_body_reader_preserves_original_frame_and_where_requests518
    a.source.frame a.source.ready.identified a.body a.bodyRead
  exact ⟨h.1,(congrArg (·.ordinal) h.1).trans (a.source.exactOrdinal.trans a.identifies.1),
    (congrArg (·.decl) h.1).trans a.source.exactDecl,h.2⟩

theorem any_g10_plain_body_comes_after_the_same_source_winner524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (chosen : Seat524) (b : OriginalPlainBody524 read chosen)
    (yes : readSignedG10PlainBody524 read gd pos rel coords permit receipt = some ⟨chosen,b⟩) :
    signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen := by
  obtain ⟨found,chosenOK,rest⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨body,bodyOK,got⟩ := Option.bind_eq_some_iff.mp rest
  have id := congrArg Sigma.fst (Option.some.inj got)
  exact chosenOK.trans (congrArg some id)

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
