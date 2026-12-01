import Yulang.GeneralDeclarativeI65I74G11EmitFromOriginalFrames525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open OriginalElection524
open WholeMerge517
open CandidateTape485
open GeneralDeclarations (Declaration)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

structure ElectedPlainSyntax525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (selected : Seat524) where
  raw : Nat
  decl : Declaration
  original : OriginalRosterCell485 p selected.visible (raw,decl)
  identifies : raw = selected.raw ∧ decl.id = selected.id
  source : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) raw decl
  seen : read selected.visible raw decl original = some (.originalMatch (.wholePlain source))

def readElectedPlainSyntax525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (selected : Seat524) : Option (ElectedPlainSyntax525 read selected) :=
  match lookup : rosterCell485 p selected.visible with
  | none => none
  | some (raw,d) =>
    if existsHere : raw = selected.raw ∧ d.id = selected.id then
      let cell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp lookup
      match found : read selected.visible raw d cell with
      | some (.originalMatch (.wholePlain source)) => some ⟨raw,d,cell,existsHere,source,found⟩
      | _ => none
    else none

theorem the_original_plain_head_is_read_back_before_compiling_its_outputs525
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {selected : Seat524}
    (a : ElectedPlainSyntax525 read selected) :
    readElectedPlainSyntax525 read selected = some a := by
  rcases a with ⟨raw,d,original,same,source,seen⟩
  have atSlot := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original
  unfold readElectedPlainSyntax525
  split
  · rename_i fail
    rw [atSlot] at fail
    cases fail
  · rename_i other row found
    cases Option.some.inj (found.symm.trans atSlot)
    rw [dite_eq_left same]
    dsimp only
    split
    · rename_i a got
      cases Option.some.inj (got.symm.trans seen)
      rfl
    · rename_i missing
      exact (missing source seen).elim

def emitSignedPlainSyntax525 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result := do
  let chosen ← signedG10PreflightFirst524 read gd pos rel coords permit receipt
  let f ← readElectedPlainSyntax525 read chosen
  let writes ← produceExplicitWritesFromSyntax525 f.source.frame f.source.ready.identified
  let table ← realizeG09PhysicalFrameTable523 frames
  let required := frameWhereKids400 f.source.frame
  let wire ← producePlainForestFromCatalogue524 table required
  let kids ← replayOriginalForest509 (readOriginalEventTable509 table) required wire
  let d := CommonRoleOutermostResolver.Dictionary.node f.decl.id kids.1
  pure ⟨dictionaryTree d,.selected d,writes ++ exactForestWrites508 kids.2⟩

theorem an_independent_positive_signed_K2_blocks_the_whole_plain_output_compiler525
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (frames : List (PhysicalOriginalFrame509 p))
    (i : Fin (visible485 p).length) (loop : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    emitSignedPlainSyntax525 read gd pos rel coords permit receipt frames = none := by
  have noWinner : signedOriginalSeat524 read gd pos rel coords permit receipt = none := by
    cases found : signedOriginalSeat524 read gd pos rel coords permit receipt with
    | none => rfl
    | some picked =>
      obtain ⟨_,_,_,_,_,noLoop,_,_⟩ :=
        (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
          read gd pos rel coords permit receipt Allowed lawful picked).mp found
      exact False.elim (noLoop i loop)
  unfold emitSignedPlainSyntax525
  rw [signed_preflight_first_has_exactly_the_same_g10_head_decision524,noWinner]
  rfl

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
