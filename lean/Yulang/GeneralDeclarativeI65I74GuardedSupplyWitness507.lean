import Yulang.GeneralDeclarativeI65I74GuardedCandidateCatalogue507

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open Producer479 (G04Producer)
open CandidateTape485
open G06Scope498

theorem independent_old_stage_authority_is_available_at_every_given_ledger507
    {p : FullProblem} (s : SourceLedger502 p) : SourceAuthority507 s := by
  refine ⟨?_,the_original_frame_list_decoder_has_exact_independent_authority502 s,
    independent_source_rows_supply_the_exact_G06_support_table502 s⟩
  intro _ _ _ _ _ stage
  exact an_actual_visit_stage_supplies_exact_G05_inputs502 stage

theorem guarded_source_certificate_package_exists_on_every_given_ledger507
    {p : FullProblem} (s : SourceLedger502 p) : SourceCertificates507 s := by
  obtain ⟨emit,qualified⟩ := the_existing_scoped_G04_replay_fills_the_signed_supply_both_ways502
  exact ⟨⟨emit,fun n gd pos rel basis event => qualified n p gd pos rel basis event⟩,
    ⟨guardedCandidateCatalogue507 s,guarded_candidate_catalogue_compiles_exactly_into_existing_G05_local_interface507 s⟩,
    (unconditionally_guarded_conflict_supplies_original_G06_interface507 s).1⟩

/-- The guarded replacement, proved without modifying or assuming the false
legacy proposition. The G04 emitter is its previous scoped existence result,
not a claim to implement the enclosing production front end. -/
theorem fixed_guarded_source_supply_holds_on_independent_original_stages507 : SourceSupply507 := by
  intro p request _reach s
  exact ⟨independent_old_stage_authority_is_available_at_every_given_ledger507 s,
    guarded_source_certificate_package_exists_on_every_given_ledger507 s,
    every_guarded_source_ledger_has_both_original_model_ranges507 s⟩

theorem g04_signed_source_producer_from_the_new_guarded_supply507
    (all : SourceSupply507) (ledgers : ∀ p : FullProblem, SourceLedger502 p) : G04Producer := by
  classical
  let emit (p : FullProblem) := (all p p.root .root (ledgers p)).2.1.signed
  refine ⟨fun n p gd pos rel basis event => (emit p).choose n p gd pos rel basis event,?_⟩
  intro n p gd pos rel basis event began
  exact ((emit p).choose_spec n gd pos rel basis event).2 began

theorem each_guarded_g05_local_verdict_has_its_preserved_full_model_evidence507
    {p : FullProblem} {s : SourceLedger502 p} (sound : SourceModelSound507 s) :
    ∀ (m : I72.Model), FitsFull p.state m → ∀ i ord d v,
      GuardedLocalVerdict507 s i ord d v → LocalModelEvidence502 s m i ord d v := by
  intro m fit i ord d v read
  cases v with
  | rigidMatch =>
    obtain ⟨cell,c,h⟩ := read
    exact ⟨cell,c,GeneralDeclarativeI65.deep_heads_sound h m fit.1⟩
  | rigidMismatch => exact ⟨read.1,sound.candidateMismatch m fit i ord d read.1 read.2⟩
  | unresolved => exact ⟨read.1,read.2.1⟩

theorem new_supply_specializes_to_g05_visits_exact_local_protocol_and_models507
    (all : SourceSupply507) (p : FullProblem) (q : I72.Request) (actual : OriginalRequest502 p.old.state p.old.root q)
    (s : SourceLedger502 (focusSource502 p q)) :
    SourceAuthority507 s ∧
    ∃ rows : List CandidateReceipt502,
      G05ExactLocalProtocol487 (readCandidateReceipt502 rows) (GuardedLocalVerdict507 s) ∧
      ∀ (m : I72.Model), FitsFull (focusSource502 p q).state m → ∀ i ord d v,
        GuardedLocalVerdict507 s i ord d v → LocalModelEvidence502 s m i ord d v := by
  obtain ⟨authority,cert,sound⟩ := all p q actual s
  obtain ⟨rows,localExact⟩ := cert.localReceipt
  exact ⟨authority,rows,localExact,each_guarded_g05_local_verdict_has_its_preserved_full_model_evidence507 sound⟩

theorem new_supply_specializes_to_unchanged_g06_interface_at_new_guarded_meaning507
    (all : SourceSupply507) (p : FullProblem) (q : I72.Request) (actual : OriginalRequest502 p.old.state p.old.root q)
    (s : SourceLedger502 (focusSource502 p q)) :
    G06SupportExact498 s.backed s.table ∧ G06FrameInputExact498 (readSourceFrame502 s) s.allowed ∧
      G06ConflictInputExact498 s.backed (readGuardedSourceClash507 s) (GuardedSourceClash507 s) := by
  obtain ⟨authority,cert,sound⟩ := all p q actual s
  refine ⟨authority.support,authority.frames,cert.clash,?_⟩
  intro key clash
  obtain ⟨d,pat,arg,_,_,_,cell,atPat,atArg,names,_,_,_,_,backed,link,typed,distinct⟩ := clash.1
  exact ⟨d,pat,arg,cell,atPat,atArg,names,backed,link,typed,distinct,sound.oldClash key clash d cell⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
