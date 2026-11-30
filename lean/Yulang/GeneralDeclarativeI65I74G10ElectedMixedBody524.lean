import Yulang.GeneralDeclarativeI65I74G10MixedHeadProducer524
import Yulang.GeneralDeclarativeI65I74G10OriginalForest524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522 GroupedG09Match522)
open WholeMerge517
open CandidateTape485
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (frameWhereKids400)
open ResidualScope508 (ReadActualEvents509 BuiltForest509 OriginalForestAddressed509 appendExactRows509 ForestCode509)

structure OriginalMixedBody524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (chosen : Seat524) where
  raw : Nat
  decl : Declaration
  here : OriginalRosterCell485 p chosen.visible (raw,decl)
  identifies : raw = chosen.raw ∧ decl.id = chosen.id
  source : GroupedG09Match522 s chosen.visible raw decl
  seen : read chosen.visible raw decl here = some (.groupedMatch source)
  body : LiteralG08Body518 p.old.state p.old.root
  bodyRead : readLiteralG08Body518 source.frame source.ready.identified = some body

def readMixedBodyAtSeat524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (chosen : Seat524) : Option (OriginalMixedBody524 read chosen) :=
  match stored : rosterCell485 p chosen.visible with
  | none => none
  | some (raw,d) =>
    if same : raw = chosen.raw ∧ d.id = chosen.id then
      let atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp stored
      match seen : read chosen.visible raw d atSource with
      | some (.groupedMatch source) =>
        match done : readLiteralG08Body518 source.frame source.ready.identified with
        | some body => some ⟨raw,d,atSource,same,source,seen,body,done⟩
        | none => none
      | _ => none
    else none

theorem the_elected_mixed_body_replays_at_the_same_physical_seat524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (a : OriginalMixedBody524 read chosen) : readMixedBodyAtSeat524 read chosen = some a := by
  rcases a with ⟨raw,d,seat,same,g,seen,b,written⟩
  have hit := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
  unfold readMixedBodyAtSeat524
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
      exact (wrong g seen).elim

theorem a_read_mixed_body_keeps_the_original_input_frame_and_exact_where_requests524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (a : OriginalMixedBody524 read chosen) :
    a.body.frame = a.source.frame ∧ a.body.frame.ordinal = chosen.raw ∧ a.body.frame.decl = a.decl ∧
      a.body.kids = frameWhereKids400 a.source.frame := by
  have h := the_body_reader_preserves_original_frame_and_where_requests518
    a.source.frame a.source.ready.identified a.body a.bodyRead
  exact ⟨h.1,(congrArg (·.ordinal) h.1).trans (a.source.original.1.trans a.identifies.1),
    (congrArg (·.decl) h.1).trans a.source.original.2,h.2⟩

def emitElectedMixed524 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (children : ReadActualEvents509 p)
    (wire : ForestCode509) : Option Checker408.Result := do
  let chosen ← electOriginalSeat524 read gate
  let literal ← readMixedBodyAtSeat524 read chosen
  emitFromPlainBody524 children literal.body wire

theorem mixed_emission_iff_the_same_unique_input_then_exact_original_forest524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (children : ReadActualEvents509 p) (r : Checker408.Result) :
    (∃ w, emitElectedMixed524 read gate children w = some r) ↔
      ∃ (chosen : Seat524) (body : OriginalMixedBody524 read chosen),
        ExactG10Winner524 read gate chosen ∧ ExactPlainRootWithOriginalWhere518 children body.body r := by
  constructor
  · rintro ⟨w,yes⟩
    obtain ⟨chosen,elected,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨body,_,found⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨chosen,body,(original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp elected,
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 ..).mp
       ⟨w,(emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524 ..).mp found⟩⟩
  · rintro ⟨chosen,body,actual,forest⟩
    obtain ⟨w,witness⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 ..).mpr forest
    have picked := (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr actual
    have ran := (emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524 ..).mpr witness
    exact ⟨w,Option.bind_eq_some_iff.mpr ⟨chosen,picked,Option.bind_eq_some_iff.mpr
      ⟨body,the_elected_mixed_body_replays_at_the_same_physical_seat524 body,ran⟩⟩⟩

theorem each_checked_mixed_output_preserves_all_input_lanes_and_actual_body_writes_in_every_postfit524
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {chosen : Seat524}
    (b : OriginalMixedBody524 read chosen) (forest : BuiltForest509 p b.body.kids)
    (m : I72.Model) (fit : FitsFull (appendExactRows509 p (literalPlainRootRows518 b.body forest)).state m) :
    FitsFull p.state m ∧
    (∀ i : Fin p.old.root.demand.arguments.length, ∃ report : FrozenGroupReport521,
      b.source.reports[i.val]? = some report ∧
      ∃ a : G08GroupAtFrame521 s b.source.frame chosen.visible i.val report, GroupAtFrameMeaning521 a m) ∧
    ∀ row ∈ literalPlainRootRows518 b.body forest, row.Means m := by
  have base := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b.body forest m fit
  refine ⟨base.1,?_,base.2⟩
  intro i
  have bound : i.val < b.source.reports.length := b.source.actualCount.symm ▸ i.isLt
  let report := b.source.reports[i.val]'bound
  have atReport : b.source.reports[i.val]? = some report := List.getElem?_eq_getElem bound
  have means := every_independently_read_argument_from_the_mixed_group_tape_has_original_meaning_in_an_old_fit521
    b.source.tape m base.1.1 i.val atReport
  exact ⟨report,atReport,Nat.zero_add i.val ▸ means⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
