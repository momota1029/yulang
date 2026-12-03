import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! A separate S3 table invariant useful for the ordered part of
S5a. Neither eligibility nor the fixed S5a theorem is assumed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5

theorem exact_typed_row_has_storage_ordinal
    {f : File} {rows : List S3.TypedRow}
    (exactTable : S3.ExactTable f rows) {j : Nat} {row : S3.TypedRow}
    (hit : rows[j]? = some row) : row.ordinal = j := by
  obtain ⟨i,s,d,origin,jOrdinal,written⟩ := exactTable.backward j row hit
  exact written.2.1.trans jOrdinal.symm

theorem eligible_seat_preserves_its_typed_row_ordinal
    {f : File} {c : Call} {row : S3.TypedRow} {s : Seat}
    (hit : seatOf f c row = some s) : s.ordinal = row.ordinal := by
  unfold seatOf at hit
  dsimp at hit
  split at hit
  · simp at hit
  · cases h : atStmt f (row.declaration.role-16) with
    | none => simp [h] at hit
    | some st =>
      cases st with
      | role r =>
        simp only [h,Option.bind_some] at hit
        split at hit
        · split at hit
          · simp_all
            exact congrArg Seat.ordinal hit.symm
          · simp at hit
        · simp at hit
      | enum | impl | recursive | call => simp [h] at hit

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
