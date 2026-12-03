import Yulang.GeneralDeclarativeI65I74SurfaceA2S5UniqueRoot603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5WhereSource603

/-! An original file can supply the elected ordinary root and its
written child boundary in one step. There is still no evidence that
a child's demand physically observes a field or follows a return. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S1 S1.File596
open SurfaceA1Goal570 (Located)

structure OriginalOrdinaryRoot (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (s : Seat) (r : S3.TypedRow) : Prop where
  only : UniqueWrittenSeat f c s
  payload : ReadSeatEvidence b f q c s r
  writtenBoundary :
    (∃ d : Impl, f.rows[s.implOwner]? = some (⟨r.span,.impl d⟩ : Located Stmt) ∧
      d.whereClause = none ∧ r.declaration.requirements = [] ∧ r.declaration.outputBinders = []) ∨
    ∃ w : Where, WrittenWhereSeatReceipt b f q s r w

theorem successful_original_unique_root_has_exact_written_child_boundary
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (got : readUniqueRootOriginal b q = some (s,r)) : OriginalOrdinaryRoot b f q c s r := by
  obtain ⟨unique,exactRow⟩ := read_unique_ordinary_root_has_exact_written_payload auth call got
  obtain ⟨d,loc,_,_⟩ := exactRow.written
  have body : atStmt f s.implOwner = some (.impl d) := by simp [atStmt,loc]
  refine ⟨unique,exactRow,?_⟩
  cases whereAt : d.whereClause with
  | none =>
    have noReq := outputless_authored_seat_does_not_acquire_a_where_obligation exactRow body whereAt
    exact Or.inl ⟨d,loc,whereAt,noReq⟩
  | some w =>
    obtain ⟨_,read⟩ := (unique_ordinary_root_read_iff_authored_election_and_payload auth call).mp got
    exact Or.inr ⟨w,original_eligible_seat_anchors_its_literal_where_argument_to_its_own_owner
      auth call read body whereAt⟩

/-- A claim contains only a seat and a fully checked typed declaration
snapshot. It is not a supplied Packet, model, or graph. -/
def checkUniqueRootOriginal (b : ByteArray) (q : Nat)
    (claim : Seat × S3.TypedRow) : Bool :=
  readUniqueRootOriginal b q == some claim

theorem checking_claimed_root_requires_the_same_whole_typed_payload
    {b : ByteArray} {q : Nat} {claim : Seat × S3.TypedRow} :
    checkUniqueRootOriginal b q claim = true ↔ readUniqueRootOriginal b q = some claim := by
  simp [checkUniqueRootOriginal]

theorem checking_claimed_root_certifies_the_written_boundary_from_original_bytes
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {row : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pass : checkUniqueRootOriginal b q (s,row) = true) : OriginalOrdinaryRoot b f q c s row :=
  successful_original_unique_root_has_exact_written_child_boundary auth call
    (checking_claimed_root_requires_the_same_whole_typed_payload.mp pass)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
