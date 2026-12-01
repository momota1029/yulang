import Yulang.GeneralDeclarativeI65I74G15WhereAt529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open RetainedFull445 (FullProblem)
open OriginalElection524
open OriginalDefault526
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485

abbrev WhereCatalogue529 (R : SourcePrimitives) {p : FullProblem}
    {s : SourceLedger502 p} (read : G09OriginalReader522 s) :=
  ∀ (seat : Seat524) (f : SelectedOutputFrame526 read seat),
    Option (SameSourceWhere529 R p f.frame)

structure ElectedWhereReport529 (R : SourcePrimitives) {p : FullProblem}
    {s : SourceLedger502 p} (read : G09OriginalReader522 s) where
  seat : Seat524
  frame : SelectedOutputFrame526 read seat
  source : SameSourceWhere529 R p frame.frame
  report : WhereReport529

def prepareOriginalWhere529 {R : SourcePrimitives} {p : FullProblem}
    {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (catalogue : WhereCatalogue529 R read) : Option (ElectedWhereReport529 R read) := do
  let ⟨seat,f⟩ ← readSelectedOutputFrame526 read gate
  let actual ← catalogue seat f
  pure ⟨seat,f,actual,actual.report⟩

theorem actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (r : ElectedWhereReport529 R read) :
    prepareOriginalWhere529 read gate cat = some r ↔
      ExactG10Winner524 read gate r.seat ∧ cat r.seat r.frame = some r.source ∧
      r.report = r.source.report := by
  constructor
  · intro h
    obtain ⟨⟨seat,f⟩,pick,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨source,matchCat,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    exact ⟨(selected_output_frame_reflects_original_complete_head_election526 ..).mp pick,matchCat,rfl⟩
  · rintro ⟨head,matchCat,evidence⟩
    obtain ⟨seat,f,actual,report⟩ := r
    have atHead :=
      (selected_output_frame_reflects_original_complete_head_election526 read gate seat f).mpr head
    simp [prepareOriginalWhere529,atHead,matchCat]
    exact evidence.symm

theorem raw_root_K2_prevents_G15_synthesis_before_looking_at_any_child_or_support529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read)
    (loops : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    prepareOriginalWhere529 read gate cat = none := by
  have stop := explicit_and_default_compilation_does_not_bypass_a_real_raw_root_return526 read gate loops
  simp [prepareOriginalWhere529,stop]

theorem replacing_support_without_changing_the_same_diagnostic_forest_does_not_change_report529
    {p : FullProblem} {R R' : SourcePrimitives}
    {f : GeneralDeclarativeI65.AuthoredBodyFrame393 p.old.state.core p.old.root}
    (a : SameSourceWhere529 R p f) (b : SameSourceWhere529 R' p f) (trees : a.trees = b.trees) :
    a.report = b.report := by
  simp [SameSourceWhere529.report,trees]

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
