import Yulang.GeneralDeclarativeI65I74G07ReplayReifiesPlan510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

theorem accepted_catalogued_packet_already_reports_exactly_its_source_tree510 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (seen : CataloguedSelectedWire509) (rows : List (RetainedEquation p.state.base))
    (ok : proposeCataloguedWrites509 s read k lo hi u r seen = some rows) :
    ∃ (d : Dictionary) (t : OriginalSelectedTree508 p p.old.root d),
      replayOriginalTree509 read p.old.root seen.visits = some ⟨d,t⟩ ∧
      r = ⟨dictionaryTree d,.selected d,exactTreeWrites508 t⟩ := by
  cases tree : replayOriginalTree509 read p.old.root seen.visits with
  | none => simp [proposeCataloguedWrites509,tree] at ok
  | some built =>
    obtain ⟨d,t⟩ := built
    cases site : readSiteInSelectedFrame509 (p:=p) t.frame k.index k.argument with
    | none => simp [proposeCataloguedWrites509,tree,site] at ok
    | some a =>
      have yes : proposePreparedWrites509 s a.val t a.property.symm k lo hi u r seen.sources = some rows := by
        simpa [proposeCataloguedWrites509,tree,site] using ok
      have exactRows :=
        (successful_prepared_write_proposal_is_exact_and_sound_only_after_application509
          s a.val t a.property.symm k lo hi u r seen.sources rows yes).1
      have contract :=
        (proposed_rows_can_be_read_exactly_for_the_independent_prepared_report509 s a.val t a.property.symm
          k lo hi u r).mp ⟨seen.sources,exactRows ▸ yes⟩
      obtain ⟨_,_,foundTree,foundSummary,foundWrites,_,_,_⟩ := contract
      have same : r = ⟨dictionaryTree d,.selected d,exactTreeWrites508 t⟩ := by
        cases r
        simp only at foundTree foundSummary foundWrites
        subst_vars
        rfl
      exact ⟨d,t,rfl,same⟩

/-- Given exact finite source request identity, re-compute the precise old
successful proposal without supplying its visit code or claimed result.
If the caller had a permissive wire spelling, this emits the canonical one. -/
theorem old_accepted_proposal_is_rebuilt_with_identical_report_and_rows510 {p : FullProblem}
    (s : SourceLedger502 p) (inputs : List (PhysicalPinnedSource510 p))
    (unique : CatalogueRequestUnique510 inputs)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (w : G07Wire508) (v : CataloguedSelectedWire509) (rows : List (RetainedEquation p.state.base))
    (decoded : decodeSelectedPackets509 k w = some v)
    (accepted : proposeFlatWrites509 s (readEventsFromPinnedInputs510 inputs) k lo hi u r w = some rows) :
    deriveProposalAtTableBound510 s inputs k lo hi u v.sources =
      some ⟨v.visits,r,encodeSelectedPackets509 k v,rows⟩ := by
  let read := readEventsFromPinnedInputs510 inputs
  obtain ⟨d,t,readTree,result⟩ :=
    accepted_catalogued_packet_already_reports_exactly_its_source_tree510 s read k lo hi u r v rows
      (by simpa [proposeFlatWrites509,Bind.bind,Option.bind,decoded,read] using accepted)
  have plan := automatic_plan_equals_the_old_successful_packet_in_an_address_unique_catalogue510
    inputs unique p.old.root v.visits (Option.isSome_iff_exists.mpr ⟨_,readTree⟩)
  change planVisitTree510 (locateUniquePinnedEvent510 inputs) (tableVisitDepth510 inputs p.old.root) p.old.root =
    some v.visits at plan
  have reencoded : proposeFlatWrites509 s read k lo hi u r (encodeSelectedPackets509 k v) = some rows := by
    simpa [proposeFlatWrites509,Bind.bind,Option.bind,decoded,read,
      selected_packets_roundtrip_using_only_the_old_three_nat_fields509] using accepted
  have fields : (⟨v.visits,v.sources⟩ : CataloguedSelectedWire509) = v := by cases v; rfl
  dsimp only [read] at readTree reencoded
  simp only [deriveProposalAtTableBound510,deriveOriginalProposal510,plan,readTree,Bind.bind,Option.bind]
  rw [← result,fields,reencoded]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
