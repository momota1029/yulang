import Yulang.GeneralDeclarativeI65I74SourceSupplyGoal502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open Producer479 (PriorPhase TypedInput InputPhaseEmission InputInspectionWire IssueIsFaithful G04Producer)
open CandidateTape485
open G06Scope498

theorem source_grant_is_the_old_exact_prior_for_authored_or_released_event502
    {n p gd} {pos : Positions n} {rel} (basis : PriorPhase) (event : TypedInput p gd pos rel) :
    InitialSourceGrant502 basis event ↔ basis.ExactFor event := Iff.rfl

theorem an_actual_visit_stage_supplies_exact_G05_inputs502
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    (visit : VisitStage502 p gd pos rel coords) :
    G05ExactVisitInputs487 p gd pos rel coords
      (sourceVisitPermission502 visit.sourceVisits) (fun ord key => (ord,key) ∈ visit.sourceVisits) :=
  ⟨fun _ _ => by simp [sourceVisitPermission502],visit.prefixClosed,visit.safe,visit.guarded,visit.started⟩

theorem independent_source_rows_supply_the_exact_G06_support_table502
    {p : FullProblem} (s : SourceLedger502 p) : G06SupportExact498 s.backed s.table :=
  ⟨s.tableAttached,s.released,s.visible⟩

theorem the_original_frame_list_decoder_has_exact_independent_authority502
    {p : FullProblem} (s : SourceLedger502 p) :
    G06FrameInputExact498 (readSourceFrame502 s) s.allowed := by
  intro a
  constructor
  · intro there
    obtain ⟨i,atIndex⟩ := List.getElem?_of_mem there
    exact ⟨[i],atIndex⟩
  · rintro ⟨token,read⟩
    rcases token with _|⟨i,_|⟨j,tail⟩⟩
    · cases read
    · exact List.mem_of_getElem? read
    · cases read

theorem shared_source_clashes_supply_the_legacy_positive_input_with_old_models502
    {p : FullProblem} {s : SourceLedger502 p} (sem : SourceModelSound502 s)
    {rows : List (G06ConflictKey498 × List Nat)}
    (readSound : ∀ key token, readClashReceipt502 rows key token = true → KnownClash502 s key)
    (readComplete : ∀ key, KnownClash502 s key → ∃ token, readClashReceipt502 rows key token = true) :
    G06ConflictInputExact498 s.backed (readClashReceipt502 rows) (KnownClash502 s) := by
  refine ⟨fun key => ⟨readComplete key,?_⟩,?_⟩
  · rintro ⟨token,yes⟩
    exact readSound key token yes
  · intro key clash
    obtain ⟨d,pattern,root,head,expected,path,roster,headAt,argAt,names,converted,
      expectedAt,tag,site,backed,alias,found,different⟩ := clash
    exact ⟨d,pattern,root,roster,headAt,argAt,names,backed,alias,found,different,
      sem.oldClash key
        ⟨d,pattern,root,head,expected,path,roster,headAt,argAt,names,converted,expectedAt,tag,
          site,backed,alias,found,different⟩ d roster⟩

theorem every_retained_fit_has_the_G05_local_meaning_evidence502
    {p : FullProblem} {s : SourceLedger502 p} (sound : SourceModelSound502 s) :
    ∀ (m : I72.Model), FitsFull p.state m → ∀ i ord d v,
      LocalVerdict502 s i ord d v → LocalModelEvidence502 s m i ord d v := by
  intro m fit i ord d v verdictProof
  cases v with
  | rigidMatch =>
    obtain ⟨roster,capture,read⟩ := verdictProof
    exact ⟨roster,capture,GeneralDeclarativeI65.deep_heads_sound read m fit.1⟩
  | rigidMismatch =>
    exact ⟨verdictProof.1,sound.candidateMismatch m fit i ord d verdictProof.1 verdictProof.2⟩
  | unresolved =>
    exact ⟨verdictProof.1,verdictProof.2.1⟩

theorem source_supply_at_the_original_root502
    (all : SourceSupply) (p : FullProblem) (s : SourceLedger502 p) :
    SourceCertificates502 s ∧ SourceModelSound502 s :=
  (all p p.root .root s).2

theorem source_supply_at_an_actual_where_child502
    (all : SourceSupply) (p : FullProblem) {parent child : I72.Request}
    (reach : OriginalRequest502 p.old.state p.old.root parent)
    (frame : GeneralDeclarativeI65.AuthoredBodyFrame393 p.old.state.core parent)
    (atChild : child ∈ GeneralDeclarativeI65.frameWhereKids400 frame)
    (s : SourceLedger502 (focusSource502 p child)) :
    SourceCertificates502 s ∧ SourceModelSound502 s :=
  (all p child (.whereChild reach frame atChild) s).2

theorem source_supply_gives_the_original_G04_producer_on_independent_ledgers502
    (all : SourceSupply) (ledgers : ∀ p : FullProblem, SourceLedger502 p) : G04Producer := by
  classical
  let witness (p : FullProblem) := (source_supply_at_the_original_root502 all p (ledgers p)).1.signed
  refine ⟨fun n p gd pos rel basis event => (witness p).choose n p gd pos rel basis event,?_⟩
  intro n p gd pos rel basis event exactPrior
  exact ((witness p).choose_spec n gd pos rel basis event).2 exactPrior

theorem source_supply_specializes_to_G05_protocol_and_full_model_soundness502
    (all : SourceSupply) (p : FullProblem) (s : SourceLedger502 p) :
    ∃ rows : List CandidateReceipt502,
      G05ExactLocalProtocol487 (readCandidateReceipt502 rows) (LocalVerdict502 s) ∧
      ∀ (m : I72.Model), FitsFull p.state m → ∀ i ord d v,
        LocalVerdict502 s i ord d v → LocalModelEvidence502 s m i ord d v := by
  obtain ⟨cert,sem⟩ := source_supply_at_the_original_root502 all p s
  obtain ⟨rows,sound,complete⟩ := cert.localReceipt
  exact ⟨rows,⟨sound,complete⟩,every_retained_fit_has_the_G05_local_meaning_evidence502 sem⟩

theorem source_supply_specializes_to_all_three_original_G06_inputs502
    (all : SourceSupply) (p : FullProblem) (s : SourceLedger502 p) :
    G06SupportExact498 s.backed s.table ∧
    G06FrameInputExact498 (readSourceFrame502 s) s.allowed ∧
    ∃ rows : List (G06ConflictKey498 × List Nat),
      G06ConflictInputExact498 s.backed (readClashReceipt502 rows) (KnownClash502 s) := by
  obtain ⟨cert,sem⟩ := source_supply_at_the_original_root502 all p s
  obtain ⟨rows,sound,complete⟩ := cert.clash
  exact ⟨independent_source_rows_supply_the_exact_G06_support_table502 s,
    the_original_frame_list_decoder_has_exact_independent_authority502 s,
    rows,shared_source_clashes_supply_the_legacy_positive_input_with_old_models502 sem sound complete⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
