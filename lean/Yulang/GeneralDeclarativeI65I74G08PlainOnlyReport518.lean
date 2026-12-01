import Yulang.GeneralDeclarativeI65I74G08PlainOnlyStructuralGate518
import Yulang.GeneralDeclarativeI65I74G08PlainRootWhereReport518
import Yulang.GeneralDeclarativeI65I74G08AttachedHeadMeaning518

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (ForestCode509 ReadActualEvents509)
open CandidateTape485 (visible485)

abbrev PlainSourceRows518 {p : FullProblem} (s : SourceLedger502 p) :=
  GeneralDeclarativeWitnessOrigins350.visible s.table

/-- Explicit all-plain route. It never retries with this verifier after
a failed mixed/legacy signed receipt. Every candidate has to be a proven
whole-plain match in every actual written argument. -/
def readPlainOnlyElectedBody518 {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) :
    Option (SelectedG08Cell518 p (PlainSourceRows518 s) × LiteralG08Body518 p.old.state p.old.root) := do
  let t ← readActualG08Roster518 read 0 (visible485 p)
  let chosen ← trySelectFromActualGate518 t (readOnlyPlainStructuralGate518 t)
  let body ← readElectedPlainBody518 chosen
  some (chosen,body)

theorem explicit_plain_only_body_elects_a_single_actual_source_candidate_after_every_visit518
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s))
    (chosen : SelectedG08Cell518 p (PlainSourceRows518 s))
    (body : LiteralG08Body518 p.old.state p.old.root)
    (run : readPlainOnlyElectedBody518 s read = some (chosen,body)) :
    (∃ t : ActualG08Roster518 p (PlainSourceRows518 s) 0 (visible485 p),
      HasReadAllActualG08Slots518 read t ∧ AllCellsAreActualPlain518 t ∧
      ActualG08UniqueSelection518 t (readOnlyPlainStructuralGate518 t) chosen) ∧
    ∃ a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) chosen.raw chosen.decl,
      chosen.evidence = .wholePlain a ∧ body.frame = a.frame := by
  obtain ⟨t,tape,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨c,pick,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨b,built,ok⟩ := Option.bind_eq_some_iff.mp run
  rcases Prod.mk.inj (Option.some.inj ok) with ⟨rfl,rfl⟩
  have matched := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ _).mp pick
  refine ⟨⟨t,successful_G08_roster_reads_each_actual_candidate_without_substituting_a_diagnostic518 read t tape,
    ((only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518 t).mp matched.2.1).2,
    matched⟩,?_⟩
  obtain ⟨a,lane,frame,_,_,_⟩ :=
    after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 c b built
  exact ⟨a,lane,frame⟩

def checkPlainOnlyRootReport518 {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    (report : Checker408.Result) (w : ForestCode509) : Bool :=
  match readPlainOnlyElectedBody518 s read with
  | none => false
  | some (_,body) => checkPlainRootWithOriginalWhere518 children body report w

theorem checked_plain_root_report_has_exact_where_and_all_original_head_meanings_in_one_model518
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    (report : Checker408.Result) (w : ForestCode509) (run : checkPlainOnlyRootReport518 s read children report w = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ∃ (chosen : SelectedG08Cell518 p (PlainSourceRows518 s)) (body : LiteralG08Body518 p.old.state p.old.root),
      readPlainOnlyElectedBody518 s read = some (chosen,body) ∧
      ExactPlainRootWithOriginalWhere518 children body report ∧
      ∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 body.frame m j.val := by
  cases elected : readPlainOnlyElectedBody518 s read with
  | none => simp [checkPlainOnlyRootReport518,elected] at run
  | some data =>
    obtain ⟨chosen,body⟩ := data
    have reports := (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
      children body report).mp ⟨w,by simpa [checkPlainOnlyRootReport518,elected] using run⟩
    obtain ⟨_,a,_,same⟩ := explicit_plain_only_body_elects_a_single_actual_source_candidate_after_every_visit518
      s read chosen body elected
    exact ⟨chosen,body,rfl,reports,
      same.symm ▸ all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
        a.completeHead m fit⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
