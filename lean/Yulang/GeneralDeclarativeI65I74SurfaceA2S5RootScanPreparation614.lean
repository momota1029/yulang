import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanViews614

/-! The existing preparation still called the old physical-position list
through S3. Use the proved scanner there too, without changing the
decoder, the declaration emitter, the scheme, or its solver. This does
not merge or remove the independent S1 / S2 / S4 checks. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 RoleScan613

def typedRowsWithRootScan (f : File) : Option (List S3.TypedRow) :=
  (scanAuthored f).mapM (S3.emit f)

theorem the_original_declaration_emission_is_exact_after_the_single_scan (f : File) :
    typedRowsWithRootScan f = S3.typedRows f := by
  simp only [typedRowsWithRootScan,S3.typedRows,authored_scan_preserves_all_original_rows_ordinals_and_spans]

def lowerDeclarationsWithRootScan (b : ByteArray) : Option (List S3.TypedRow) := do
  let f ← decodeOriginalAssociatedFile b
  typedRowsWithRootScan f

theorem the_same_original_decoder_and_typed_output_are_kept_on_all_bytes (b : ByteArray) :
    lowerDeclarationsWithRootScan b = S3.lowerOriginal b := by
  simp only [lowerDeclarationsWithRootScan,S3.lowerOriginal,the_original_declaration_emission_is_exact_after_the_single_scan]

def prepareOriginalWithRootScan (b : ByteArray) (q : Nat) : Option Prepared := do
  let origins ← recoverLexicalTransfer b
  let declarations ← lowerDeclarationsWithRootScan b
  let scheme ← S4.lowerOriginal b q
  let leastModel ← solveAssignment scheme bottomParams
  return ⟨origins,declarations,scheme,leastModel⟩

theorem source_scan_does_not_change_the_original_preparation_or_principal_model
    (b : ByteArray) (q : Nat) : prepareOriginalWithRootScan b q = prepareOriginal b q := by
  simp only [prepareOriginalWithRootScan,prepareOriginal,
    the_same_original_decoder_and_typed_output_are_kept_on_all_bytes]

def rosterOriginalWithRootScan (b : ByteArray) (q : Nat) : Option (Prepared × List Seat) := do
  let p ← prepareOriginalWithRootScan b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations)

theorem exact_s3_source_scan_keeps_the_full_original_typed_roster
    (b : ByteArray) (q : Nat) : rosterOriginalWithRootScan b q = rosterOriginal b q := by
  simp only [rosterOriginalWithRootScan,rosterOriginal,
    source_scan_does_not_change_the_original_preparation_or_principal_model] <;> rfl

def readIndexedWithRootScan (b : ByteArray) (q : Nat) : Option IndexedEntry := do
  let (p,ss) ← rosterOriginalWithRootScan b q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return ⟨⟨p,s,c⟩,r⟩

theorem the_public_scan_entry_keeps_the_exact_authored_role_and_bytes_of_the_existing_entry
    (b : ByteArray) (q : Nat) : readIndexedWithRootScan b q = readIndexedEntry b q := by
  simp only [readIndexedWithRootScan,readIndexedEntry,exact_s3_source_scan_keeps_the_full_original_typed_roster] <;> rfl

/-- Keep the same ordered list used by the S3 emitter for child and wire
observations later. The lexical receipt identifies the original file,
so no new source observation is accepted from a caller. -/
def prepareWithSharedEntries (b : ByteArray) (q : Nat) : Option (Prepared × List Entry) := do
  let origins ← recoverLexicalTransfer b
  let entries := scanAuthored origins.file
  let declarations ← entries.mapM (S3.emit origins.file)
  let scheme ← S4.lowerOriginal b q
  let leastModel ← solveAssignment scheme bottomParams
  return (⟨origins,declarations,scheme,leastModel⟩,entries)

theorem every_shared_preparation_is_exact_and_carries_its_own_authored_scan
    (b : ByteArray) (q : Nat) :
    prepareWithSharedEntries b q =
      (prepareOriginal b q).map (fun p => (p,scanAuthored p.origins.file)) := by
  cases h : recoverLexicalTransfer b with
  | none => simp [prepareWithSharedEntries,prepareOriginal,h]
  | some t =>
    have authored := (recoverLexicalTransfer_iff_original_reference.mp h).1
    have decode := (original_file_decoder_iff_actual_written_file b t.file).mpr authored
    simp only [prepareWithSharedEntries,prepareOriginal,h,S3.lowerOriginal,decode,
      Bind.bind,Option.bind_some,S3.typedRows,authored_scan_preserves_all_original_rows_ordinals_and_spans]
    cases (I116.authoredEntries t.file).mapM (S3.emit t.file) <;>
      cases low : S4.lowerOriginal b q <;> simp [Option.bind] <;>
      rename_i scheme <;> cases solveAssignment scheme bottomParams <;> rfl

def rosterWithSharedEntries (b : ByteArray) (q : Nat) :
    Option (Prepared × List Seat × List Entry) := do
  let (p,entries) ← prepareWithSharedEntries b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations,entries)

theorem every_shared_roster_has_the_same_original_seats_and_authored_scan
    (b : ByteArray) (q : Nat) :
    rosterWithSharedEntries b q =
      (rosterOriginal b q).map (fun (p,ss) => (p,ss,scanAuthored p.origins.file)) := by
  simp only [rosterWithSharedEntries,rosterOriginal,every_shared_preparation_is_exact_and_carries_its_own_authored_scan]
  cases r : prepareOriginal b q with
  | none => rfl
  | some p =>
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    cases h : atStmt p.origins.file q with
    | none => simp
    | some stmt => cases stmt <;> simp [Option.bind]

/-- Only the original bytes and original occurrence cross the entry. -/
def readIndexedWithSharedEntries (b : ByteArray) (q : Nat) :
    Option (IndexedEntry × List Entry) := do
  let (p,ss,entries) ← rosterWithSharedEntries b q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return (⟨⟨p,s,c⟩,r⟩,entries)

theorem every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan
    (b : ByteArray) (q : Nat) :
    readIndexedWithSharedEntries b q =
      (readIndexedEntry b q).map (fun x => (x,scanAuthored x.entry.before.origins.file)) := by
  simp only [readIndexedWithSharedEntries,readIndexedEntry,every_shared_roster_has_the_same_original_seats_and_authored_scan]
  cases rst : rosterOriginal b q with
  | none => rfl
  | some result =>
    obtain ⟨p,ss⟩ := result
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    cases ss with
    | nil => rfl
    | cons s tail =>
      cases tail with
      | cons a b => rfl
      | nil =>
        cases call : atStmt p.origins.file q with
        | none => simp
        | some c =>
          cases c <;> simp [Option.bind]
          cases role : atStmt p.origins.file s.roleOwner with
          | none => simp
          | some r => cases r <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
