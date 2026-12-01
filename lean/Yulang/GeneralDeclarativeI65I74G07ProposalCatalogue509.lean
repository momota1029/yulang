import Yulang.GeneralDeclarativeI65I74G07ProposedWrites509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)

def proposeCataloguedWrites509 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (v : CataloguedSelectedWire509) : Option (List (RetainedEquation p.state.base)) :=
  match replayOriginalTree509 read p.old.root v.visits with
  | none => none
  | some ⟨_,t⟩ =>
    match readSiteInSelectedFrame509 (p := p) t.frame k.index k.argument with
    | none => none
    | some found => proposePreparedWrites509 s found.val t found.property.symm k lo hi u r v.sources

def OriginalCataloguedProposal509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (rows : List (RetainedEquation p.state.base)) : Prop :=
  ∃ (d : Dictionary) (t : OriginalSelectedTree508 p p.old.root d) (a : OriginalResidualSite508 p),
    OriginalTreeAddressed509 read t ∧ t.frame = a.frame ∧
    OriginalPreparedProposal509 s a t k lo hi u r ∧ rows = originalTreeRows509 t

private theorem proposal_has_exact_rows_before_looking_at_models509 {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (same : t.frame = a.frame)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (v : PreparedSelectedWire509) (rows : List (RetainedEquation p.state.base))
    (ok : proposePreparedWrites509 s a t same k lo hi u r v = some rows) :
    rows = originalTreeRows509 t :=
  (successful_prepared_write_proposal_is_exact_and_sound_only_after_application509 s a t same k lo hi u r v rows ok).1

theorem exactly_original_addressed_prewrite_reports_propose_their_rows509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (rows : List (RetainedEquation p.state.base)) :
    (∃ w, proposeCataloguedWrites509 s read k lo hi u r w = some rows) ↔
      OriginalCataloguedProposal509 s read k lo hi u r rows := by
  constructor
  · rintro ⟨w,ran⟩
    cases tree : replayOriginalTree509 read p.old.root w.visits with
    | none => simp [proposeCataloguedWrites509,tree] at ran
    | some built =>
      obtain ⟨d,t⟩ := built
      cases hit : readSiteInSelectedFrame509 (p := p) t.frame k.index k.argument with
      | none => simp [proposeCataloguedWrites509,tree,hit] at ran
      | some a =>
        have proposed : proposePreparedWrites509 s a.val t a.property.symm k lo hi u r w.sources = some rows := by
          simpa [proposeCataloguedWrites509,tree,hit] using ran
        have sameRows := proposal_has_exact_rows_before_looking_at_models509 s a.val t a.property.symm k lo hi u r
          w.sources rows proposed
        subst rows
        exact ⟨d,t,a.val,a_replayed_tree_uses_only_exact_catalogue_events509 read p.old.root w.visits ⟨d,t⟩ tree,
          a.property.symm,(proposed_rows_can_be_read_exactly_for_the_independent_prepared_report509
            s a.val t a.property.symm k lo hi u r).mp ⟨w.sources,proposed⟩,rfl⟩
  · rintro ⟨d,t,a,ordinary,frame,truth,rfl⟩
    obtain ⟨w,replayed⟩ := every_addressed_tree_replays_its_original_event_order509 read t ordinary
    obtain ⟨v,prepared⟩ := (proposed_rows_can_be_read_exactly_for_the_independent_prepared_report509
      s a t frame k lo hi u r).mpr truth
    have key := truth.2.1
    have i : a.index = k.index := congrArg G07Key508.index key
    have j : a.headArgument = k.argument := congrArg G07Key508.argument key
    have found := each_actual_selected_frame_site_has_the_same_physical_locator509 a frame.symm
    rw [i,j] at found
    exact ⟨⟨w,v⟩,by simp [proposeCataloguedWrites509,replayed,found,prepared]⟩

theorem an_independent_proposal_is_the_same_original_prewrite_report509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (rows : List (RetainedEquation p.state.base))
    (proposal : OriginalCataloguedProposal509 s read k lo hi u r rows) :
    ExactResidualReport508 p s (.selected k lo hi u r) := by
  obtain ⟨d,t,a,_,same,prepared,_⟩ := proposal
  obtain ⟨safe,key,tree,verdict,writes,read,named,use,useKey,argument⟩ := prepared
  exact ⟨safe,a,use,d,t,key,useKey,same,tree,verdict,writes,read,named,argument⟩

def proposeFlatWrites509 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (v : G07Wire508) : Option (List (RetainedEquation p.state.base)) := do
  let decoded ← decodeSelectedPackets509 k v
  proposeCataloguedWrites509 s read k lo hi u r decoded

theorem old_nat_fields_can_exactly_propose_unretained_original_writes509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (rows : List (RetainedEquation p.state.base)) :
    (∃ w, proposeFlatWrites509 s read k lo hi u r w = some rows) ↔
      OriginalCataloguedProposal509 s read k lo hi u r rows := by
  rw [← exactly_original_addressed_prewrite_reports_propose_their_rows509 s read k lo hi u r rows]
  constructor
  · rintro ⟨w,ran⟩
    obtain ⟨v,_,readBack⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨v,readBack⟩
  · rintro ⟨w,ran⟩
    exact ⟨encodeSelectedPackets509 k w,by simp [proposeFlatWrites509,
      selected_packets_roundtrip_using_only_the_old_three_nat_fields509,ran]⟩

theorem a_successful_flat_proposal_means_the_same_report_in_every_postwrite_fit509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (v : G07Wire508) (rows : List (RetainedEquation p.state.base))
    (ok : proposeFlatWrites509 s read k lo hi u r v = some rows) :
    rows.map decodeRowWrite509 = r.writes ∧
      ∀ m, FitsFull (appendExactRows509 p rows).state m →
        ExactResidualEvidence508 (appendExactRows509 p rows) (appendSourceLedger509 rows s)
          m (.selected k lo hi u r) := by
  obtain ⟨w,_,readBack⟩ := Option.bind_eq_some_iff.mp ok
  cases tree : replayOriginalTree509 read p.old.root w.visits with
  | none => simp [proposeCataloguedWrites509,tree] at readBack
  | some built =>
    obtain ⟨d,t⟩ := built
    cases found : readSiteInSelectedFrame509 (p := p) t.frame k.index k.argument with
    | none => simp [proposeCataloguedWrites509,tree,found] at readBack
    | some hit =>
      exact (successful_prepared_write_proposal_is_exact_and_sound_only_after_application509
        s hit.val t hit.property.symm k lo hi u r w.sources rows
        (by simpa [proposeCataloguedWrites509,tree,found] using readBack)).2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
