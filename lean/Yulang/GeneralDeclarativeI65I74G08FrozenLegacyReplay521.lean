import Yulang.GeneralDeclarativeI65I74G08PlainCoverageMap521
import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521
import Yulang.GeneralDeclarativeI65I74G08PairedSourceEpoch520
import Yulang.GeneralDeclarativeI65I74G08ExactReadyMixedReport520
import Yulang.GeneralDeclarativeI65I74G08OpenSignedBodyReport519

set_option maxHeartbeats 49000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open CandidateTape485
open ResidualScope508 (ReadActualEvents509 ForestCode509)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def frozenReportsFromLegacyPlain521 (vis : Nat) (packets : List PlainArgumentPacket518) :
    List FrozenGroupReport521 := packets.map fun pkt => .inl ⟨vis,pkt.1⟩

def freezeAlreadyAttachedPlainTape521
    {p : FullProblem} (s : SourceLedger502 p)
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (vis : Nat)
    (cell : OriginalRosterCell485 p vis (f.ordinal,f.decl)) (out : f.decl.OutputOnly)
    {i packets} : (t : OriginalPlainArgumentTape518 (s:=p.old.state) f (PlainSourceRows518 s) i packets) →
    OrderedFrozenGroups521 s f vis i (frozenReportsFromLegacyPlain521 vis packets)
  | .nil => .nil
  | .cons slot localJudgment tail =>
    .cons (.plain rfl slot (priorAttachedPlainSource521 s localJudgment vis cell)
      (each_C518_plain_packet_already_discharge_its_frozen_G08_source_and_exact_body_attachment521
        s localJudgment vis cell out).1) (freezeAlreadyAttachedPlainTape521 s vis cell out tail)

/-- C518/C519/C520 can use their original literals as inputs to the
fixed-scope positive reader without changing the winning address.
Authorizing/electing that winner remains an external step. -/
def freezeAlreadyElectedPlainBody521
    {p : FullProblem} (s : SourceLedger502 p)
    (winner : SelectedG08Cell518 p (PlainSourceRows518 s))
    (a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) winner.raw winner.decl)
    (body : LiteralG08Body518 p.old.state p.old.root) (same : body.frame = a.frame) :
    BodyFromFrozenGroups521 s a.frame winner.visible (frozenReportsFromLegacyPlain521 winner.visible a.packets) := by
  have seat : OriginalRosterCell485 p winner.visible (a.frame.ordinal,a.frame.decl) := by
    rw [a.exactOrdinal,a.exactDecl]
    exact winner.actual
  refine ⟨?_,?_,?_,freezeAlreadyAttachedPlainTape521 s winner.visible seat a.ready.outputOnly a.completeHead.supplied,
    body,same⟩
  · simpa only [frozenReportsFromLegacyPlain521,List.length_map] using a.completeHead.nonempty
  · simpa only [frozenReportsFromLegacyPlain521,List.length_map] using a.completeHead.argumentCount
  · simpa only [frozenReportsFromLegacyPlain521,List.length_map] using a.completeHead.patternCount

theorem any_existing_elected_plain_body_and_original_where_report_has_a_frozen_complete_numeric_replay521
    {p : FullProblem} (s : SourceLedger502 p)
    (winner : SelectedG08Cell518 p (PlainSourceRows518 s))
    (a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) winner.raw winner.decl)
    (body : LiteralG08Body518 p.old.state p.old.root) (same : body.frame = a.frame)
    (children : ReadActualEvents509 p) (r : Checker408.Result)
    (original : ExactPlainRootWithOriginalWhere518 children body r) :
    ∃ packets code, packets.map Prod.fst = frozenReportsFromLegacyPlain521 winner.visible a.packets ∧
      checkFrozenGroupBodyReport521 s a.frame a.ready.identified winner.visible packets children r code = true :=
  an_independent_complete_frozen_group_tape_and_literal_where_report_have_finite_joint_packets521
    s a.frame a.ready.identified winner.visible _ children r (freezeAlreadyElectedPlainBody521 s winner a body same) original

theorem a_C520_paired_exact_original_report_reuses_its_unchanged_Where_B6_with_fixed_G08_packets521
    {p : FullProblem} {s : SourceLedger502 p} {ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)}
    {children : ReadActualEvents509 p} {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {Authorized : Nat → CandidateVisitKey485 n → Prop} {report : Checker408.Result}
    (old : LiteralReadyPairedReport520 s ask children gd pos rel coords Authorized report) :
    ∃ packets code, packets.map Prod.fst = frozenReportsFromLegacyPlain521 old.chosen.visible old.plain.packets ∧
      checkFrozenGroupBodyReport521 s old.plain.frame old.plain.ready.identified old.chosen.visible
        packets children report code = true :=
  any_existing_elected_plain_body_and_original_where_report_has_a_frozen_complete_numeric_replay521
    s old.chosen old.plain old.body old.exactFrame children report
      ⟨old.rawSafe,old.whereForest,old.exactChildren,old.exactTree,old.verdict,old.writes⟩

theorem a_C520_guarded_outer_exact_report_reuses_its_original_signed_winners_literal_Where_B6_with_fixed_packets521
    {p : FullProblem} {s : SourceLedger502 p} {wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)}
    {children : ReadActualEvents509 p} {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {Authorized : Nat → CandidateVisitKey485 n → Prop} {report : Checker408.Result}
    (old : LiteralReadyMixedReport520 s wire children gd pos rel coords Authorized report) :
    ∃ packets code, packets.map Prod.fst = frozenReportsFromLegacyPlain521 old.selected.visible old.positive.packets ∧
      checkFrozenGroupBodyReport521 s old.positive.frame old.positive.ready.identified old.selected.visible
        packets children report code = true :=
  any_existing_elected_plain_body_and_original_where_report_has_a_frozen_complete_numeric_replay521
    s old.selected old.positive old.body old.originalBody children report
      ⟨old.rawSafe,old.childrenAtBody,old.originalKids,old.dictionary,old.verdict,old.writes⟩


theorem a_C518_successful_all_plain_source_report_has_exact_frozen_replay_without_re_election521
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    (report : Checker408.Result) (oldCode : ForestCode509)
    (run : checkPlainOnlyRootReport518 s read children report oldCode = true) :
    ∃ (c : SelectedG08Cell518 p (PlainSourceRows518 s))
      (a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) c.raw c.decl) (packets : List FrozenGroupWire521) (code : ForestCode509),
        c.evidence = .wholePlain a ∧ packets.map Prod.fst = frozenReportsFromLegacyPlain521 c.visible a.packets ∧
        checkFrozenGroupBodyReport521 s a.frame a.ready.identified c.visible packets children report code = true := by
  cases elected : readPlainOnlyElectedBody518 s read with
  | none => simp [checkPlainOnlyRootReport518,elected] at run
  | some data =>
    obtain ⟨c,b⟩ := data
    have original := (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
      children b report).mp ⟨oldCode,by simpa [checkPlainOnlyRootReport518,elected] using run⟩
    obtain ⟨_,a,lane,frame⟩ :=
      explicit_plain_only_body_elects_a_single_actual_source_candidate_after_every_visit518 s read c b elected
    obtain ⟨packets,fc,ordered,accept⟩ :=
      any_existing_elected_plain_body_and_original_where_report_has_a_frozen_complete_numeric_replay521
        s c a b frame children report original
    exact ⟨c,a,packets,fc,lane,ordered,accept⟩

theorem a_C519_successful_signed_open_report_keeps_its_original_exact_chosen_address_when_replayed521
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (report : Checker408.Result) (oldCode : ForestCode509)
    (run : checkOpenSignedPlainReport519 s read children gd pos rel coords allow receipt report oldCode = true) :
    ∃ (c : SelectedG08Cell518 p (PlainSourceRows518 s))
      (a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) c.raw c.decl) (packets : List FrozenGroupWire521) (code : ForestCode509),
        c.evidence = .wholePlain a ∧ packets.map Prod.fst = frozenReportsFromLegacyPlain521 c.visible a.packets ∧
        checkFrozenGroupBodyReport521 s a.frame a.ready.identified c.visible packets children report code = true := by
  cases elected : readOpenSignedElectedPlainBody519 s read gd pos rel coords allow receipt with
  | none => simp [checkOpenSignedPlainReport519,elected] at run
  | some data =>
    obtain ⟨c,b⟩ := data
    have original := (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
      children b report).mp ⟨oldCode,by simpa [checkOpenSignedPlainReport519,elected] using run⟩
    obtain ⟨_,_,a,lane,frame,_⟩ :=
      an_open_signed_winner_reads_only_the_same_whole_plain_B6_and_keeps_every_original_rival519
        s read gd pos rel coords allow receipt (fun o k => allow o k = true) (fun _ _ => Iff.rfl) c b elected
    obtain ⟨packets,fc,ordered,accept⟩ :=
      any_existing_elected_plain_body_and_original_where_report_has_a_frozen_complete_numeric_replay521
        s c a b frame children report original
    exact ⟨c,a,packets,fc,lane,ordered,accept⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
