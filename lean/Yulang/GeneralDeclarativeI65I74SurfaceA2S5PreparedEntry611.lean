import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalIngress610

/-! Reuse the real prepared context at the file entry instead of
throwing away the ordinary root seat after creating a Packet. This is
not a public certification interface accepting a Prepared or Packet. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610

structure PreparedEntry where
  before : Prepared
  root : Seat
  call : Call

def PreparedEntry.packet (e : PreparedEntry) (q : Nat) : Packet :=
  packetForPrepared e.before q e.root.roleOwner

def readPreparedEntry (b : ByteArray) (q : Nat) : Option PreparedEntry := do
  let (p,seats) ← rosterOriginal b q
  let [s] := seats | none
  let f := p.origins.file
  let .call c ← atStmt f q | none
  let [(i,_)] := I116.eligibleRoles f c | none
  if s.roleOwner == i then some ⟨p,s,c⟩ else none

theorem prepared_entry_projects_exactly_to_the_old_lowerer (b : ByteArray) (q : Nat) :
    (readPreparedEntry b q).map (fun e => e.packet q) = lowerOriginalPacket b q := by
  cases ready : rosterOriginal b q with
  | none => simp [readPreparedEntry,lowerOriginalPacket,ready]
  | some x =>
    obtain ⟨p,seats⟩ := x
    cases seats with
    | nil => simp [readPreparedEntry,lowerOriginalPacket,ready]
    | cons s tail =>
      cases tail with
      | cons next rest => simp [readPreparedEntry,lowerOriginalPacket,ready]
      | nil =>
        cases written : atStmt p.origins.file q with
        | none => simp [readPreparedEntry,lowerOriginalPacket,ready,written]
        | some stmt =>
          cases stmt <;> simp [readPreparedEntry,lowerOriginalPacket,ready,written]
          rename_i c
          cases roles : I116.eligibleRoles p.origins.file c with
          | nil => simp
          | cons a tail =>
            cases tail with
            | cons next rest => simp
            | nil =>
              obtain ⟨i,r⟩ := a
              by_cases same : s.roleOwner = i
              · simp [same,PreparedEntry.packet]
              · simp [same]

theorem read_prepared_entry_recovers_its_written_call_and_singleton_roster
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (read : readPreparedEntry b q = some e) :
    AuthoredFile b e.before.origins.file ∧ CallAt e.before.origins.file q e.call ∧
      rosterOriginal b q = some (e.before,[e.root]) := by
  have lowers : lowerOriginalPacket b q = some (e.packet q) := by
    rw [←prepared_entry_projects_exactly_to_the_old_lowerer,read]
    rfl
  have auth := (lower_original_packet_recovers_an_authored_file_and_call_without_input_assumptions lowers).1
  change AuthoredFile b e.before.origins.file at auth
  cases ready : rosterOriginal b q with
  | none => simp [readPreparedEntry,ready] at read
  | some x =>
    obtain ⟨p,seats⟩ := x
    cases seats with
    | nil => simp [readPreparedEntry,ready] at read
    | cons s tail =>
      cases tail with
      | cons next rest => simp [readPreparedEntry,ready] at read
      | nil =>
        cases written : atStmt p.origins.file q with
        | none => simp [readPreparedEntry,ready,written] at read
        | some stmt =>
          cases stmt <;> simp [readPreparedEntry,ready,written] at read
          rename_i c
          cases roles : I116.eligibleRoles p.origins.file c with
          | nil => simp [roles] at read
          | cons a tail =>
            cases tail with
            | cons next rest => simp [roles] at read
            | nil =>
              obtain ⟨i,r⟩ := a
              by_cases same : s.roleOwner = i
              · simp [roles,same] at read
                subst e
                exact ⟨auth,written,rfl⟩
              · simp [roles,same] at read

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
