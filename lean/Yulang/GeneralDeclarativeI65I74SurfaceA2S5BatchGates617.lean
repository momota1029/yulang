import Yulang.GeneralDeclarativeI65I74SurfaceA2S5BatchPreparation617

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617

open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613 RootReuse614 RankShare615 RosterShare616 SourceRoster616
open SurfaceA1Goal570 (Located RecBinder)

def seatsAt (x : SharedInput) (q : Nat) : Option (Prepared × List Seat × List Entry) := do
  let (p,entries) ← prepareAt x q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations,entries)

def indexedAt (x : SharedInput) (q : Nat) : Option (IndexedEntry × List Entry) := do
  let (p,ss,entries) ← seatsAt x q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return (⟨⟨p,s,c⟩,r⟩,entries)

def evalAt (x : SharedInput) (q : Nat) : Option (Report × I116.FileWire) := do
  let (i,entries) ← indexedAt x q
  pairWithCachedRootScan q i entries

theorem original_entry_from_shared_source_keeps_every_original_one_call_result
    (b : ByteArray) (q : Nat) :
    (buildSharedInput b).bind (fun x => evalAt x q) = evalSourceRoster616 b q := by
  have h := preparing_from_the_shared_source_matches_the_single_original_preparation b q
  cases sh : buildSharedInput b with
  | none =>
    have hp : prepareFromSourceRoster616 b q = none := by simpa [sh] using h.symm
    simp [evalSourceRoster616,readSourceRosterEntry616,sourceRosterSeats616,hp]
  | some x =>
    have hp : prepareAt x q = prepareFromSourceRoster616 b q := by simpa [sh] using h
    simp only [Option.bind_some,evalAt,indexedAt,seatsAt,evalSourceRoster616,
      readSourceRosterEntry616,sourceRosterSeats616,←hp] <;> rfl

def evalBatch617 (b : ByteArray) (qs : List Nat) : List (Option (Report × I116.FileWire)) :=
  match buildSharedInput b with
  | none => qs.map fun _ => none
  | some x => qs.map (evalAt x)

theorem batch_preserves_order_duplicates_and_failures_for_every_original_byte_list
    (b : ByteArray) (qs : List Nat) :
    evalBatch617 b qs = qs.map (evalSourceRoster616 b) := by
  cases h : buildSharedInput b with
  | none =>
    simp only [evalBatch617,h]
    congr
    funext q
    simpa [h] using original_entry_from_shared_source_keeps_every_original_one_call_result b q
  | some x =>
    simp only [evalBatch617,h]
    congr
    funext q
    simpa [h] using original_entry_from_shared_source_keeps_every_original_one_call_result b q


theorem batch_index_from_source_does_not_replace_the_written_call
    (b : ByteArray) (q : Nat) :
    (buildSharedInput b).bind (fun x => indexedAt x q) = readSourceRosterEntry616 b q := by
  have h := preparing_from_the_shared_source_matches_the_single_original_preparation b q
  cases sh : buildSharedInput b with
  | none =>
    have hp : prepareFromSourceRoster616 b q = none := by simpa [sh] using h.symm
    simp [readSourceRosterEntry616,sourceRosterSeats616,hp]
  | some x =>
    have hp : prepareAt x q = prepareFromSourceRoster616 b q := by simpa [sh] using h
    simp only [Option.bind_some,indexedAt,seatsAt,readSourceRosterEntry616,sourceRosterSeats616,←hp] <;> rfl

abbrev Proposed := Nat × Report × I116.FileWire

def legacyAt (x : SharedInput) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match indexedAt x q with
  | none => false
  | some (i,entries) =>
    match pairWithCachedRootScan q i entries with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks i.entry.before.origins.file q w

def checkBatchPhysical617 (b : ByteArray) (claims : List Proposed) : List Bool :=
  match buildSharedInput b with
  | none => claims.map fun _ => false
  | some x => claims.map fun (q,r,w) => decide (evalAt x q = some (r,w))

def checkBatchLegacy617 (b : ByteArray) (claims : List Proposed) : List Bool :=
  match buildSharedInput b with
  | none => claims.map fun _ => false
  | some x => claims.map fun (q,r,w) => legacyAt x q r w

theorem batch_physical_claims_keep_every_original_verdict_in_order
    (b : ByteArray) (claims : List Proposed) :
    checkBatchPhysical617 b claims =
      claims.map (fun (q,r,w) => physicalSourceRoster616 b q r w) := by
  cases h : buildSharedInput b with
  | none =>
    simp only [checkBatchPhysical617,h]
    congr
    funext claim
    rcases claim with ⟨q,r,w⟩
    have hm : evalSourceRoster616 b q = none := by
      simpa [h] using (original_entry_from_shared_source_keeps_every_original_one_call_result b q).symm
    simp [physicalSourceRoster616,hm]
  | some x =>
    simp only [checkBatchPhysical617,h]
    congr
    funext claim
    rcases claim with ⟨q,r,w⟩
    have hm : evalAt x q = evalSourceRoster616 b q := by
      simpa [h] using original_entry_from_shared_source_keeps_every_original_one_call_result b q
    simp [physicalSourceRoster616,hm]

theorem batch_legacy_claims_keep_every_original_verdict_in_order
    (b : ByteArray) (claims : List Proposed) :
    checkBatchLegacy617 b claims =
      claims.map (fun (q,r,w) => legacySourceRoster616 b q r w) := by
  cases h : buildSharedInput b with
  | none =>
    simp only [checkBatchLegacy617,h]
    congr
    funext claim
    rcases claim with ⟨q,r,w⟩
    have hm : readSourceRosterEntry616 b q = none := by
      simpa [h] using (batch_index_from_source_does_not_replace_the_written_call b q).symm
    simp [legacySourceRoster616,hm]
  | some x =>
    simp only [checkBatchLegacy617,h]
    congr
    funext claim
    rcases claim with ⟨q,r,w⟩
    have hm : indexedAt x q = readSourceRosterEntry616 b q := by
      simpa [h] using batch_index_from_source_does_not_replace_the_written_call b q
    simp only [legacyAt,legacySourceRoster616,hm] <;> rfl

/-- No theorem assumes an accepted input. Apply the universal result to
two actual authored calls with the same field name, repetition and a bad address. -/
theorem batch_exact_on_the_real_dual_owner_input_with_an_invalid_and_repeated_call :
    evalBatch617 twoSameFieldOwners616.text.toByteArray [13,10000,12,13,0] =
      [13,10000,12,13,0].map (evalSourceRoster616 twoSameFieldOwners616.text.toByteArray) :=
  batch_preserves_order_duplicates_and_failures_for_every_original_byte_list ..

/-- The output position addresses its own claim, even if another entry in the
same list refers to the same original call. -/
theorem batch_physical_position_recovers_its_own_written_file_and_complete_wire
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w)) :
    (checkBatchPhysical617 b claims)[k]? = some true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [batch_physical_claims_keep_every_original_verdict_in_order,List.getElem?_map,written,
    Option.map_some,Option.some.injEq]
  exact roster_physical_gate_recovers_authored_file_and_all_written_slots

/-- Legacy projection is unchanged on the given claim at the given list index. -/
theorem batch_legacy_position_recovers_its_own_written_file_and_frozen_evidence
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w)) :
    (checkBatchLegacy617 b claims)[k]? = some true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [batch_legacy_claims_keep_every_original_verdict_in_order,List.getElem?_map,written,
    Option.map_some,Option.some.injEq]
  exact roster_legacy_gate_recovers_authored_file_and_frozen_legacy_evidence

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617
