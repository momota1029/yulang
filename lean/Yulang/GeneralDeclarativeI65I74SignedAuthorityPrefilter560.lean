import Yulang.GeneralDeclarativeI65I74SignedRootIndices560

namespace Yulang.GeneralDeclarativeI65.I72.Producer479
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions oldPosition)
open InputCoordinates475 (rawAt SamePhaseInputObservation478 recoverOldStamps478 first first_is_exact)
open GeneralDeclarativeWitnessOrigins350 (Table)
open NativeProducer465 (CheckedPhase checkPhaseOrigin checksOriginValue
  finite_phase_origin_check_iff_literal_placed_active_row)
open GeneralDeclarativeWitnessNativeValue360 (Write)
open RecordTrail455 (checkOriginalRoute)

def compareAuthorTables560 (a b : Table) : Bool :=
  decide (a.authored = b.authored ∧ a.produced = b.produced ∧ a.released = b.released)

theorem compare_author_tables_exact560 (a b : Table) :
    compareAuthorTables560 a b = true ↔ a = b := by
  cases a
  cases b
  simp only [compareAuthorTables560, decide_eq_true_eq, Table.mk.injEq]

def compareSignedReports560 (a b : SamePhaseInputObservation478) : Bool :=
  decide (a.frame = b.frame ∧ a.rootArgument = b.rootArgument ∧ a.outcome = b.outcome)

theorem compare_signed_reports_exact560 (a b : SamePhaseInputObservation478) :
    compareSignedReports560 a b = true ↔ a = b := by
  cases a
  cases b
  simp only [compareSignedReports560, decide_eq_true_eq, SamePhaseInputObservation478.mk.injEq]

def preservesRecordedReads560 (basis : PriorPhase) (input : AuthoredIssueData) : Bool :=
  match basis.recordedReads with
  | none => true
  | some rs => decide (input.references.reads = rs)

/-- The first occurrence of the actual root lower in the exact recovered
stamp stream has the original raw ordinal and authored ordinal. -/
def checksFirstAuthoredRead560 (p : FullProblem) {n : Nat}
    (pos : Positions n) (basis : PriorPhase) (route : RouteWire n)
    (input : AuthoredIssueData) : Bool :=
  let site := route.trail.cursor.which
  match oldPosition pos site with
  | .rowPos _ _ => false
  | .logical lower =>
    (recoverOldStamps478 (rawAt p).equations basis.authors.authored input.references.reads).any
      fun rows => (first lower rows).any fun hit =>
        decide (hit.raw = (pos.cells.get site).oldOrdinal ∧ hit.author = input.rootAuthorOrdinal)

def checksPhysicalAssociation560 (p : FullProblem) {n : Nat}
    (pos : Positions n) (basis : PriorPhase) (route : RouteWire n)
    (input : ReleasedIssueData) : Bool :=
  let ordinal := (pos.cells.get route.trail.cursor.which).oldOrdinal
  match (rawAt p).equations[ordinal]? with
  | none => false
  | some row => basis.completed.any fun a =>
      decide (a.rawOrdinal = ordinal ∧ a.row = row ∧
        a.write = input.write ∧ a.originOrdinal = input.originOrdinal)

/-- Static part of release validation. The existing origin value and
recorded route are read at their exact ordinals; the active native
release is not supplied by this test. -/
def checksLiteralReleaseOrigin560 (p : FullProblem) {n : Nat}
    (pos : Positions n) (route : RouteWire n) (input : ReleasedIssueData) : Bool :=
  let ordinal := (pos.cells.get route.trail.cursor.which).oldOrdinal
  match (rawAt p).equations[ordinal]?, p.old.state.core.origins[input.originOrdinal]? with
  | some row, some source =>
      checksOriginValue input.write source && checkOriginalRoute p.old.state.core source row.left
  | _, _ => false

theorem checked_release_root_retains_literal_origin560
    (p : FullProblem) {n : Nat} (pos : Positions n)
    (phase : CheckedPhase p.old.state.core) (route : RouteWire n) (input : ReleasedIssueData)
    (accepted : checkReleasedRoot p pos phase route input = true) :
    checksLiteralReleaseOrigin560 p pos route input = true := by
  let ordinal := (pos.cells.get route.trail.cursor.which).oldOrdinal
  cases raw : (rawAt p).equations[ordinal]? with
  | none => simp [checkReleasedRoot, ordinal, raw] at accepted
  | some row =>
    have released : checkPhaseOrigin phase input.write row.left input.originOrdinal = true := by
      simpa [checkReleasedRoot, ordinal, raw] using accepted
    cases source : p.old.state.core.origins[input.originOrdinal]? with
    | none => simp [checkPhaseOrigin, source] at released
    | some placed =>
      have run : (checksOriginValue input.write placed &&
          checkOriginalRoute p.old.state.core placed row.left &&
          (GeneralDeclarativeWitnessNativeRelease360.checkExactRelease phase.world.board
            phase.gate input.write).isSome) = true := by
        simpa [checkPhaseOrigin, source] using released
      simpa [checksLiteralReleaseOrigin560, ordinal, raw, source] using
        (Bool.and_eq_true_iff.mp run).1

/-- The ordinary snapshot and native board are unchanged; only the
release grant is emptied. This is a comparison of possible inputs,
not a change to an actual phase. -/
def samePhaseWithoutGrants560 {s : GeneralDeclarativeI65.State}
    (phase : CheckedPhase s) : CheckedPhase s :=
  { phase with gate := ⟨[]⟩ }

theorem cleared_grants_refuse_the_same_native_write560
    {s : GeneralDeclarativeI65.State} (phase : CheckedPhase s)
    (write : Write) (logical ordinal : Nat) :
    checkPhaseOrigin (samePhaseWithoutGrants560 phase) write logical ordinal = false := by
  cases ran : checkPhaseOrigin (samePhaseWithoutGrants560 phase) write logical ordinal with
  | false => rfl
  | true =>
    have good := (finite_phase_origin_check_iff_literal_placed_active_row ..).mp ran
    obtain ⟨opened⟩ := good.2.2
    have missing := opened.released.granted
    simp [samePhaseWithoutGrants560] at missing

theorem clearing_only_grants_blocks_the_same_release_reader560
    (p : FullProblem) (gd : CheckedTable p.old.state.core.current) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (phase : CheckedPhase p.old.state.core)
    (route : RouteWire n) (input : ReleasedIssueData) :
    readReleasedIssueAtRoute p gd pos rel (samePhaseWithoutGrants560 phase) route input = none := by
  have denied : checkReleasedRoot p pos (samePhaseWithoutGrants560 phase) route input = false := by
    dsimp only [checkReleasedRoot]
    split
    · exact cleared_grants_refuse_the_same_native_write560 phase _ _ _
    · rfl
  simp [readReleasedIssueAtRoute, denied]

/-- An actual successful release cannot be validated for every actual
phase by one outcome that ignores which phase is used. The frozen
propositional entry asks for an independently witnessed event instead. -/
theorem phase_blind_output_cannot_replay_every_actual_release560
    (p : FullProblem) (gd : CheckedTable p.old.state.core.current) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (phase : CheckedPhase p.old.state.core)
    (route : RouteWire n) (input : ReleasedIssueData) (report : SamePhaseInputObservation478)
    (accepted : readReleasedIssueAtRoute p gd pos rel phase route input = some report) :
    ¬ ∃ output : Option SamePhaseInputObservation478,
      ∀ actual : CheckedPhase p.old.state.core,
        output = readReleasedIssueAtRoute p gd pos rel actual route input := by
  rintro ⟨out, same⟩
  have positive := (same phase).trans accepted
  have refused := (same (samePhaseWithoutGrants560 phase)).trans
    (clearing_only_grants_blocks_the_same_release_reader560 p gd pos rel phase route input)
  have impossible := positive.symm.trans refused
  cases impossible

/-- A rejection-only filter for the frozen signed data. An association
does not supply the old world, active board, grant, or source derivation. -/
def signedAuthorityPrefilter560 (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n))
    (basis : PriorPhase) (reported : SamePhaseInputObservation478)
    (wire : InputInspectionWire n) : Bool :=
  match wire.payload with
  | .authored input =>
      compareAuthorTables560 input.manifest basis.authors &&
        preservesRecordedReads560 basis input &&
        checksFirstAuthoredRead560 p pos basis wire.route input &&
        ((readSourceIssueAtRoute p gd pos rel wire.route input).any
          (fun actual => compareSignedReports560 actual reported))
  | .released input =>
      checksPhysicalAssociation560 p pos basis wire.route input &&
        checksLiteralReleaseOrigin560 p pos wire.route input &&
        ((readRoute p gd pos rel wire.route).any
          (fun actual => compareSignedReports560 actual reported))

theorem faithful_signed_inputs_pass_their_physical_authority_prefilter560
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    {basis : PriorPhase} {wire : InputInspectionWire n}
    (e : TypedInput p gd pos rel) (faithful : IssueIsFaithful basis e wire) :
    signedAuthorityPrefilter560 p gd pos rel basis e.report wire = true := by
  have localProof := faithful.2
  unfold signedAuthorityPrefilter560
  cases eb : e.backing <;> cases wb : wire.payload <;> rw [eb, wb] at localProof
  · rename_i srcEvidence input
    have preserved : preservesRecordedReads560 basis input = true := by
      unfold preservesRecordedReads560
      split
      · rfl
      · rename_i rs recorded
        exact decide_eq_true (localProof.2.2.2.2.1.1 rs recorded)
    have firstRead : checksFirstAuthoredRead560 p pos basis wire.route input = true := by
      have located : oldPosition pos wire.route.trail.cursor.which =
          .logical e.head.orig.capture.lower := by
        rw [faithful.1.2.2.1]
        exact e.atPoint
      have ord : (pos.cells.get wire.route.trail.cursor.which).oldOrdinal = e.rawOrdinal := by
        rw [faithful.1.2.2.1, e.physicalRow]
      obtain ⟨rows, recovered, ⟨root, chosen, raw, auth⟩, _⟩ := localProof.2.2.2.2.1.2
      simp [checksFirstAuthoredRead560, located, recovered, first_is_exact.mpr chosen, ord, raw, auth]
    simp [(compare_author_tables_exact560 ..).mpr localProof.1, preserved, firstRead,
      localProof.2.2.2.2.2, (compare_signed_reports_exact560 ..).mpr rfl]
  · exact False.elim localProof
  · exact False.elim localProof
  · rename_i owner phase written origin derived completed active input
    have ord : (pos.cells.get wire.route.trail.cursor.which).oldOrdinal = e.rawOrdinal := by
      rw [faithful.1.2.2.1, e.physicalRow]
    have association : checksPhysicalAssociation560 p pos basis wire.route input = true := by
      simp only [checksPhysicalAssociation560, ord, e.existingRoot, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨owner, e.rawOrdinal, e.rootRow, input.write, input.originOrdinal⟩,
        localProof.2.2.1, rfl, rfl, rfl, rfl⟩
    have pair : checksLiteralReleaseOrigin560 p pos wire.route input = true ∧
        readRoute p gd pos rel wire.route = some e.report := by
      have accepted := localProof.2.2.2
      unfold readReleasedIssueAtRoute at accepted
      split at accepted
      · rename_i ran
        exact ⟨checked_release_root_retains_literal_origin560 p pos phase wire.route input ran,
          accepted⟩
      · cases accepted
    simp [association, pair.1, pair.2, (compare_signed_reports_exact560 ..).mpr rfl]

def signedEntryDataPrefilter560 (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (basis : PriorPhase)
    (report : SamePhaseInputObservation478) (wire : InputInspectionWire n × List (Fin n)) : Bool :=
  acceptsSignedRootIndices560 p pos rel wire.2 &&
    signedAuthorityPrefilter560 p gd pos rel basis report wire.1

theorem exact_signed_input_passes_the_full_data_prefilter560
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {basis : PriorPhase}
    {report : SamePhaseInputObservation478} {wire : InputInspectionWire n × List (Fin n)}
    (exact : SignedEntryMeaning560 p gd pos rel basis report wire) :
    signedEntryDataPrefilter560 p gd pos rel basis report wire = true := by
  obtain ⟨event, _, faithful, roots, rfl⟩ := exact
  exact Bool.and_eq_true_iff.mpr ⟨(request_signed_root_indices_exact560 ..).mpr roots,
    faithful_signed_inputs_pass_their_physical_authority_prefilter560 event faithful⟩

theorem a_rejected_signed_prefilter_has_no_original_accepted_event560
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {basis : PriorPhase}
    {report : SamePhaseInputObservation478} {wire : InputInspectionWire n × List (Fin n)}
    (no : signedEntryDataPrefilter560 p gd pos rel basis report wire = false) :
    ¬ SignedEntryMeaning560 p gd pos rel basis report wire :=
  fun exact => Bool.false_ne_true (no.symm.trans (exact_signed_input_passes_the_full_data_prefilter560 exact))

theorem a_release_cannot_pass_with_no_completed_association560
    (p : FullProblem) {n : Nat} (pos : Positions n) (basis : PriorPhase)
    (route : RouteWire n) (input : ReleasedIssueData) (missing : basis.completed = []) :
    checksPhysicalAssociation560 p pos basis route input = false := by
  dsimp only [checksPhysicalAssociation560]
  split
  · rfl
  · simp [missing]

end Yulang.GeneralDeclarativeI65.I72.Producer479
