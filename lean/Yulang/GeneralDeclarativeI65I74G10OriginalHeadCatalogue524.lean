import Yulang.GeneralDeclarativeI65I74G10AutomaticPlainTape524
import Yulang.GeneralDeclarativeI65I74G10GuardedReader524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)
open GeneralDeclarations (Declaration)

structure PlainFrameInput524 (p : FullProblem) where
  frame : AuthoredBodyFrame393 p.old.state.core p.old.root
  ready : DeclarationReady (authoredRegistry p.old.state.core.current) frame.decl

def automaticPlainCandidate524 {p : FullProblem} (s : SourceLedger502 p) (raw : Nat) (d : Declaration)
    (f : PlainFrameInput524 p) : Option (PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) raw d) := do
  if f.frame.ordinal = raw ∧ f.frame.decl = d then
    let packets ← synthesizeCompletePlainHead524 (s := p.old.state) f.frame (PlainSourceRows518 s)
    readPlainCandidateAtOriginalSlot518 (PlainSourceRows518 s) raw d f.frame f.ready packets
  else none

theorem an_actual_checked_plain_frame_replays_without_any_argument_report524
    {p : FullProblem} (s : SourceLedger502 p) (raw : Nat) (d : Declaration) (f : PlainFrameInput524 p)
    (same : f.frame.ordinal = raw ∧ f.frame.decl = d)
    (packets : List PlainArgumentPacket518)
    (exact : PlainWholeHead518 (s := p.old.state) f.frame (PlainSourceRows518 s) packets) :
    (automaticPlainCandidate524 s raw d f).isSome = true := by
  have found := (synthesize_complete_plain_head_is_defined_iff_there_is_an_independent_supported_whole_head524
    f.frame (PlainSourceRows518 s)).mpr ⟨packets,⟨exact⟩⟩
  obtain ⟨ws,got⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨actual,read⟩ := an_automatic_complete_plain_head_reads_through_the_existing_exact_head_reader524
    f.frame (PlainSourceRows518 s) ws got
  simp [automaticPlainCandidate524,same,got,readPlainCandidateAtOriginalSlot518,read]

def automaticPlainCatalogue524 {p : FullProblem} (s : SourceLedger502 p) (frames : List (PlainFrameInput524 p))
    (raw : Nat) (d : Declaration) : Option (PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) raw d) :=
  frames.findSome? (automaticPlainCandidate524 s raw d)

theorem automatic_plain_catalogue_is_defined_at_every_independently_covered_original_slot524
    {p : FullProblem} (s : SourceLedger502 p) (frames : List (PlainFrameInput524 p))
    (raw : Nat) (d : Declaration) (f : PlainFrameInput524 p) (member : f ∈ frames)
    (same : f.frame.ordinal = raw ∧ f.frame.decl = d)
    (packets : List PlainArgumentPacket518)
    (exact : PlainWholeHead518 (s := p.old.state) f.frame (PlainSourceRows518 s) packets) :
    (automaticPlainCatalogue524 s frames raw d).isSome = true := by
  simp only [automaticPlainCatalogue524,List.isSome_findSome?,List.any_eq_true]
  exact ⟨f,member,an_actual_checked_plain_frame_replays_without_any_argument_report524 s raw d f same packets exact⟩

/-- Finite projection of two actual source lanes. When a scoped
external reader returns a typed assessment it is preserved, including
defer. A failed plain search needs independent ready clash evidence
before any guarded negative can enter the roster. -/
def automaticPlainOrGuarded524 {p : FullProblem} (s : SourceLedger502 p)
    (frames : List (PlainFrameInput524 p)) (other : G09OriginalReader522 s) :
    G09OriginalReader522 s :=
  fun i raw d cell =>
    match other i raw d cell with
    | some supplied => some supplied
    | none =>
      match automaticPlainCatalogue524 s frames raw d with
      | some plain => some (.originalMatch (.wholePlain plain))
      | none => (synthesizeReadyOuterRival520 s i raw d).map
          MergedAmbiguity522.Assessment522.guardedMiss

theorem alternative_actual_assessments_including_defer_are_not_retried_or_rewritten524
    {p : FullProblem} (s : SourceLedger502 p) (frames : List (PlainFrameInput524 p))
    (other : G09OriginalReader522 s) {i raw d} (cell : OriginalRosterCell485 p i (raw,d))
    (a : MergedAmbiguity522.Assessment522 s i raw d) (supplied : other i raw d cell = some a) :
    automaticPlainOrGuarded524 s frames other i raw d cell = some a := by
  simp [automaticPlainOrGuarded524,supplied]

theorem an_unhandled_original_slot_is_not_incompatible_after_an_unsuccessful_plain_search524
    {p : FullProblem} (s : SourceLedger502 p) (frames : List (PlainFrameInput524 p))
    (other : G09OriginalReader522 s) {i raw d} (cell : OriginalRosterCell485 p i (raw,d))
    (absent : other i raw d cell = none) (plain : automaticPlainCatalogue524 s frames raw d = none)
    (noClash : synthesizeReadyOuterRival520 s i raw d = none) :
    automaticPlainOrGuarded524 s frames other i raw d cell = none := by
  simp [automaticPlainOrGuarded524,absent,plain,noClash]

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
