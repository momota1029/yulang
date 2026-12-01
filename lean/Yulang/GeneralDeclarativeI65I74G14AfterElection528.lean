import Yulang.GeneralDeclarativeI65I74G14SameModel528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open OriginalDefault526
open OriginalElection524
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485

abbrev ProjectionCatalogue528 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) :=
  ∀ (seat : Seat524) (f : SelectedOutputFrame526 read seat),
    Option (∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 f.frame i)

structure ElectedProjectionReport528 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) where
  seat : Seat524
  frame : SelectedOutputFrame526 read seat
  source : ∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 frame.frame i
  rows : List ProjectionWire528

/-- Selection and preflight are the existing G10 steps. A projection
catalogue and any retained-row consequences are used only afterwards. -/
def prepareElectedProjections528 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : ProjectionCatalogue528 read) : Option (ElectedProjectionReport528 read) := do
  let ⟨seat,frame⟩ ← readSelectedOutputFrame526 read gate
  let source ← catalogue seat frame
  pure ⟨seat,frame,source,produceProjectionTape528 source⟩

theorem prepared_projection_report_is_exact_at_the_already_elected_original_frame528
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : ProjectionCatalogue528 read) (o : ElectedProjectionReport528 read) :
    prepareElectedProjections528 read gate catalogue = some o ↔
      ExactG10Winner524 read gate o.seat ∧
      catalogue o.seat o.frame = some o.source ∧
      ExactProjectionTape528 o.source o.rows := by
  constructor
  · intro run
    obtain ⟨⟨seat,fr⟩,picked,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨source,sc,pureOut⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj pureOut
    exact ⟨(selected_output_frame_reflects_original_complete_head_election526 ..).mp picked,sc,rfl⟩
  · rintro ⟨winner,sc,tape⟩
    have picked := (selected_output_frame_reflects_original_complete_head_election526 read gate o.seat o.frame).mpr winner
    obtain ⟨seat,fr,source,rows⟩ := o
    change rows = produceProjectionTape528 source at tape
    subst rows
    simp [prepareElectedProjections528,picked,sc]

def checkElectedProjections528 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : ProjectionCatalogue528 read) (rows : List ProjectionWire528) : Bool :=
  ((prepareElectedProjections528 read gate catalogue).map fun out => decide (rows = out.rows)).getD false

theorem exact_elected_projection_checker_accepts_no_invented_address_or_role528
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : ProjectionCatalogue528 read) (rows : List ProjectionWire528) :
    checkElectedProjections528 read gate catalogue rows = true ↔
      ∃ o : ElectedProjectionReport528 read,
        ExactG10Winner524 read gate o.seat ∧
        catalogue o.seat o.frame = some o.source ∧ ExactProjectionTape528 o.source rows := by
  constructor
  · intro check
    cases h : prepareElectedProjections528 read gate catalogue with
    | none => simp [checkElectedProjections528,h] at check
    | some o =>
      have same : rows = o.rows := by simpa [checkElectedProjections528,h] using check
      have source := (prepared_projection_report_is_exact_at_the_already_elected_original_frame528 ..).mp h
      exact ⟨o,source.1,source.2.1,same.symm ▸ source.2.2⟩
  · rintro ⟨o,winner,sc,rowsExact⟩
    let expected := {o with rows := rows}
    have prepared := (prepared_projection_report_is_exact_at_the_already_elected_original_frame528
      read gate catalogue expected).mpr ⟨winner,sc,rowsExact⟩
    simp [checkElectedProjections528,prepared,expected]

theorem raw_K2_is_still_processed_before_any_projection_row_or_residual528
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : ProjectionCatalogue528 read) (rows : List ProjectionWire528)
    (loops : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    prepareElectedProjections528 read gate catalogue = none ∧
      checkElectedProjections528 read gate catalogue rows = false := by
  have stop := explicit_and_default_compilation_does_not_bypass_a_real_raw_root_return526 read gate loops
  simp [prepareElectedProjections528,checkElectedProjections528,stop]

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
