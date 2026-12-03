import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankShare615
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanPreparation614

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 RoleScan613 RootReuse614

/-- Only one recovered lexical transfer; the same walk supplies the ordered
S3/route entries and the S2 table, without exposing either to the caller. -/
def prepareWithRanks615 (b : ByteArray) (q : Nat) : Option (Prepared × List Entry) := do
  let origins ← recoverLexicalTransfer b
  let views := scanOriginalWithRanks615 origins.file
  let declarations ← views.1.mapM (S3.emit origins.file)
  let scheme ← lowerSchemeFromRanks615 origins views.2 q
  let leastModel ← solveAssignment scheme bottomParams
  return (⟨origins,declarations,scheme,leastModel⟩,views.1)

theorem exact_ranked_preparation_keeps_the_original_principal_result_and_declarations
    (b : ByteArray) (q : Nat) : prepareWithRanks615 b q = prepareWithSharedEntries b q := by
  cases h : recoverLexicalTransfer b with
  | none => simp [prepareWithRanks615,prepareWithSharedEntries,h]
  | some t =>
    simp only [prepareWithRanks615,prepareWithSharedEntries,h, Bind.bind, Option.bind_some,
      one_lexical_receipt_and_its_exact_ranks_preserve_the_entire_original_S4_scheme h q]
    have he : (scanOriginalWithRanks615 t.file).1 = scanAuthored t.file :=
      congrArg Prod.fst (fused_scan_keeps_the_full_entry_list_and_each_s2_ordinal t.file)
    simp only [he]

def rosterWithRanks615 (b : ByteArray) (q : Nat) :
    Option (Prepared × List Seat × List Entry) := do
  let (p,entries) ← prepareWithRanks615 b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations,entries)

theorem ranked_roster_keeps_the_original_seats_and_authored_scan
    (b : ByteArray) (q : Nat) :
    rosterWithRanks615 b q =
      (rosterOriginal b q).map (fun (p,ss) => (p,ss,scanAuthored p.origins.file)) := by
  simp only [rosterWithRanks615,rosterOriginal,exact_ranked_preparation_keeps_the_original_principal_result_and_declarations,every_shared_preparation_is_exact_and_carries_its_own_authored_scan]
  cases r : prepareOriginal b q with
  | none => rfl
  | some p =>
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    cases h : atStmt p.origins.file q with
    | none => simp
    | some stmt => cases stmt <;> simp [Option.bind]

/-- Only the original bytes and original occurrence cross the entry. -/
def readRankedEntry615 (b : ByteArray) (q : Nat) :
    Option (IndexedEntry × List Entry) := do
  let (p,ss,entries) ← rosterWithRanks615 b q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return (⟨⟨p,s,c⟩,r⟩,entries)

theorem ranked_entry_keeps_the_original_indexed_entry_and_single_scan
    (b : ByteArray) (q : Nat) :
    readRankedEntry615 b q =
      (readIndexedEntry b q).map (fun x => (x,scanAuthored x.entry.before.origins.file)) := by
  simp only [readRankedEntry615,readIndexedEntry,ranked_roster_keeps_the_original_seats_and_authored_scan]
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

theorem ranked_entry_is_exactly_the_C614_entry (b : ByteArray) (q : Nat) :
    readRankedEntry615 b q = readIndexedWithSharedEntries b q :=
  (ranked_entry_keeps_the_original_indexed_entry_and_single_scan b q).trans
    (every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan b q).symm


open SurfaceA2Goal594.Actual

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
/-- Apply the exact preparation bridge to a genuine authored call. Both output
sites remain present in the scheme actually handed to the solver. -/
theorem the_fused_preparation_really_delivers_the_two_written_slots_to_S4 :
    ∃ p, prepareWithRanks615 positive.text.toByteArray 11 =
        some (p,scanAuthored positive) ∧
      ExactPreparation positive.text.toByteArray positive 11 seedCall p ∧
      ((p.scheme.originalPrefix.reservations.filter (fun r => r.source == 7)).map
        (fun r => (r.kind,r.implOrdinal,r.id))) =
          [(.whereResult,2,63),(.implResult,2,62)] := by
  have auth := authored_scope_has_exact_range positive_actual_canonical_grammar
  obtain ⟨p,received,exactP⟩ := one_original_input_prepares_all_four_stages_without_selection
    auth positive_call_at_11
  refine ⟨p,?_,exactP,?_⟩
  · rw [exact_ranked_preparation_keeps_the_original_principal_result_and_declarations,
      every_shared_preparation_is_exact_and_carries_its_own_authored_scan,received]
    simp only [Option.map_some,exactP.fromSource.1]
  · rw [exactP.scheme.prefixExact.2.2.2.2.2.2.2.2.1]
    decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
