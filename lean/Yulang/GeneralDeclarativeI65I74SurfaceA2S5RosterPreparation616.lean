import Yulang.GeneralDeclarativeI65I74SurfaceA2S4SourceRoster616
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankedPrepare615

/-! Change only the internal source-driven preparation. The entry exposes
the same original bytes and call index, not a recursive roster. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RosterShare616

open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 RoleScan613 RankShare615 SourceRoster616

def prepareFromSourceRoster616 (b : ByteArray) (q : Nat) : Option (Prepared × List Entry) := do
  let origins ← recoverLexicalTransfer b
  let views := scanOriginalWithRanks615 origins.file
  let declarations ← views.1.mapM (S3.emit origins.file)
  let scheme ← lowerWithSourceRoster616 origins views.2 q
  let leastModel ← solveAssignment scheme bottomParams
  return (⟨origins,declarations,scheme,leastModel⟩,views.1)

theorem shared_source_roster_preserves_preparation_and_the_entire_principal_assignment
    (b : ByteArray) (q : Nat) :
    prepareFromSourceRoster616 b q = prepareWithRanks615 b q := by
  cases h : recoverLexicalTransfer b with
  | none => simp [prepareFromSourceRoster616,prepareWithRanks615,h]
  | some t =>
    simp only [prepareFromSourceRoster616,prepareWithRanks615,h,Bind.bind,Option.bind_some,
      sharing_the_recursive_list_preserves_the_entire_ranked_correlated_scheme]

def sourceRosterSeats616 (b : ByteArray) (q : Nat) :
    Option (Prepared × List Seat × List Entry) := do
  let (p,entries) ← prepareFromSourceRoster616 b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return (p,collect f c p.declarations,entries)

theorem same_roster_preparation_preserves_full_ordered_typed_seats
    (b : ByteArray) (q : Nat) :
    sourceRosterSeats616 b q = rosterWithRanks615 b q := by
  simp only [sourceRosterSeats616,rosterWithRanks615,
    shared_source_roster_preserves_preparation_and_the_entire_principal_assignment] <;> rfl

def readSourceRosterEntry616 (b : ByteArray) (q : Nat) :
    Option (IndexedEntry × List Entry) := do
  let (p,ss,entries) ← sourceRosterSeats616 b q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return (⟨⟨p,s,c⟩,r⟩,entries)

theorem source_roster_entry_equals_the_original_ranked_entry_on_all_bytes
    (b : ByteArray) (q : Nat) :
    readSourceRosterEntry616 b q = readRankedEntry615 b q := by
  simp only [readSourceRosterEntry616,readRankedEntry615,
    same_roster_preparation_preserves_full_ordered_typed_seats] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RosterShare616
