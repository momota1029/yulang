import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReadSeat603

/-! Finite ordinary root election at a known list receiver. A unique
root can then be read, but no child or final dictionary is selected here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S1 S1.File596

def UniqueWrittenSeat (f : File) (c : Call) (s : Seat) : Prop :=
  WrittenListSeat f c s ∧ ∀ t, WrittenListSeat f c t → t = s

def readUniqueRootOriginal (b : ByteArray) (q : Nat) : Option (Seat × S3.TypedRow) := do
  let (_,[s]) ← rosterOriginal b q | none
  let row ← readSeatOriginal b q s
  return (s,row)

theorem exact_roster_is_singleton_iff_unique_authored_seat
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {ss : List Seat} (exactRows : ExactOriginalRoster b f q c p ss) (s : Seat) :
    ss = [s] ↔ UniqueWrittenSeat f c s := by
  constructor
  · intro single
    exact ⟨(exactRows.membership s).mp (by simp [single]),
      fun t found => by simpa [single] using (exactRows.membership t).mpr found⟩
  · rintro ⟨written,only⟩
    have someSeat := (exactRows.membership s).mpr written
    cases ss with
    | nil => simp at someSeat
    | cons a rest =>
      have aIs : a = s := only a ((exactRows.membership a).mp (by simp))
      cases rest with
      | nil => simp [aIs]
      | cons b tail =>
        have bIs : b = s := only b ((exactRows.membership b).mp (by simp))
        have strict := (List.pairwise_cons.mp exactRows.physicalOrder).1 b (by simp)
        simp [aIs,bIs] at strict

theorem unique_ordinary_root_read_iff_authored_election_and_payload
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    readUniqueRootOriginal b q = some (s,r) ↔
      UniqueWrittenSeat f c s ∧ readSeatOriginal b q s = some r := by
  obtain ⟨p,ss,ran,ex⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
  constructor
  · intro read
    cases ss with
    | nil => simp [readUniqueRootOriginal,ran] at read
    | cons t rest =>
      cases rest with
      | nil =>
        cases held : readSeatOriginal b q t with
        | none => simp [readUniqueRootOriginal,ran,held] at read
        | some row =>
          simp [readUniqueRootOriginal,ran,held] at read
          obtain ⟨rfl,rfl⟩ := read
          exact ⟨(exact_roster_is_singleton_iff_unique_authored_seat ex _).mp rfl,held⟩
      | cons t' tail => simp [readUniqueRootOriginal,ran] at read
  · rintro ⟨unique,read⟩
    have single := (exact_roster_is_singleton_iff_unique_authored_seat ex s).mpr unique
    simp [readUniqueRootOriginal,ran,single,read]

theorem read_unique_ordinary_root_has_exact_written_payload
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (got : readUniqueRootOriginal b q = some (s,r)) :
    UniqueWrittenSeat f c s ∧ ReadSeatEvidence b f q c s r := by
  obtain ⟨unique,read⟩ := (unique_ordinary_root_read_iff_authored_election_and_payload auth call).mp got
  exact ⟨unique,any_successful_original_seat_read_has_the_exact_source_payload auth call read⟩

theorem competing_or_missing_authored_seats_do_not_read_unique_root
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (noUnique : ∀ s, ¬ UniqueWrittenSeat f c s) :
    readUniqueRootOriginal b q = none := by
  cases result : readUniqueRootOriginal b q with
  | none => rfl
  | some pair =>
    obtain ⟨s,r⟩ := pair
    exact False.elim (noUnique s (read_unique_ordinary_root_has_exact_written_payload auth call result).1)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
