import Yulang.GeneralDeclarativeI65I74SignedRootIndices560

namespace Yulang.GeneralDeclarativeI65.I72.Producer479
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions oldPosition)
open InputCoordinates475 (rawAt SamePhaseInputObservation478 recoverOldStamps478 first first_is_exact)
open GeneralDeclarativeWitnessOrigins350 (Table)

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
    have read : readRoute p gd pos rel wire.route = some e.report := by
      have accepted := localProof.2.2.2
      unfold readReleasedIssueAtRoute at accepted
      split at accepted
      · exact accepted
      · cases accepted
    simp [association, read, (compare_signed_reports_exact560 ..).mpr rfl]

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
