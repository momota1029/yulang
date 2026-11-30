import Yulang.GeneralDeclarativeI65I74G10ElectedMixedBody524
import Yulang.GeneralDeclarativeI65I74G10PreflightFirst524
import Yulang.GeneralDeclarativeI65I74G11SyntaxReflection525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522 GroupedG09Match522)
open OriginalElection524
open CandidateTape485
open GeneralDeclarations (Declaration)

/-- Only the elected source head is read here; no B6 annotation, report,
or where-body is used to decide which original seat matched. -/
structure ElectedExplicitFrame525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (chosen : Seat524) where
  raw : Nat
  decl : Declaration
  here : OriginalRosterCell485 p chosen.visible (raw,decl)
  identifies : raw = chosen.raw ∧ decl.id = chosen.id
  source : GroupedG09Match522 s chosen.visible raw decl
  seen : read chosen.visible raw decl here = some (.groupedMatch source)

def readElectedExplicitFrame525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (chosen : Seat524) : Option (ElectedExplicitFrame525 read chosen) :=
  match stored : rosterCell485 p chosen.visible with
  | none => none
  | some (raw,d) =>
    if same : raw = chosen.raw ∧ d.id = chosen.id then
      let atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp stored
      match seen : read chosen.visible raw d atSource with
      | some (.groupedMatch source) => some ⟨raw,d,atSource,same,source,seen⟩
      | _ => none
    else none

theorem the_same_elected_source_frame_has_an_exact_read_before_any_B6_lookup525
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (a : ElectedExplicitFrame525 read chosen) : readElectedExplicitFrame525 read chosen = some a := by
  rcases a with ⟨raw,d,here,identifies,source,seen⟩
  have exactCell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr here
  unfold readElectedExplicitFrame525
  split
  · rename_i miss
    rw [exactCell] at miss
    cases miss
  · rename_i other alt got
    cases Option.some.inj (got.symm.trans exactCell)
    rw [dite_eq_left identifies]
    dsimp only
    split
    · rename_i new actual
      cases Option.some.inj (actual.symm.trans seen)
      rfl
    · rename_i missing
      exact (missing source seen).elim

def readSelectedSyntax525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) :
    Option ((chosen : Seat524) × ElectedExplicitFrame525 read chosen) := do
  let chosen ← electPreflightFirst524 read gate
  let frame ← readElectedExplicitFrame525 read chosen
  pure ⟨chosen,frame⟩

theorem a_selected_explicit_frame_comes_from_the_same_complete_ordered_election525
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (chosen : Seat524) (frame : ElectedExplicitFrame525 read chosen) :
    readSelectedSyntax525 read gate = some ⟨chosen,frame⟩ ↔ ExactG10Winner524 read gate chosen := by
  rw [←original_election_is_exactly_unique_matched_seat_of_complete_independent_list524]
  unfold readSelectedSyntax525
  rw [raw_and_signed_preflight_can_short_circuit_before_any_g10_assessment_without_changing_election524]
  constructor
  · intro ok
    obtain ⟨seat,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨sameFrame,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    have same : seat = chosen := congrArg Sigma.fst (Option.some.inj eq)
    exact same ▸ h
  · intro ok
    simp [ok,the_same_elected_source_frame_has_an_exact_read_before_any_B6_lookup525 frame]

theorem source_compilation_cannot_bypass_a_real_raw_K2_even_with_a_claimed_safe_gate525
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485)
    (loops : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    readSelectedSyntax525 read gate = none := by
  simp [readSelectedSyntax525,electPreflightFirst524,(OpenTail414.check_raw_demand_cycle_exact496 ..).mpr loops]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
