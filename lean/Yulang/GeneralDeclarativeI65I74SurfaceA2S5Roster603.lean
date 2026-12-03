import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Single603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Rank602

/-! Both membership directions pass through the exact checked table.
The candidate order is the retained physical impl order, not a sorting
by role name or by associated-output data. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

theorem computed_roster_iff_direct_written_seat
    {f : File} {c : Call} {rows : List S3.TypedRow}
    (scope : SyntaxScope f) (table : S3.ExactTable f rows) (s : Seat) :
    s ∈ collect f c rows ↔ WrittenListSeat f c s := by
  unfold collect
  constructor
  · intro found
    obtain ⟨row,mem,run⟩ := List.mem_filterMap.mp found
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨i,sp,d,written,_,w⟩ := table.backward j row hit
    exact (computed_seat_of_written_row_gives_direct_original_seat written w run).1
  · intro direct
    obtain ⟨r,d,v,hr,hi,hm,hd,hname,head,rank⟩ := direct
    obtain ⟨loc,atRow,tag⟩ := Option.map_eq_some_iff.mp hi
    have real : f.rows[s.implOwner]? = some (⟨loc.span,.impl d⟩ : Located Stmt) := by
      cases loc
      simp_all
    obtain ⟨row,atTyped,w⟩ := table.forward _ _ _ real
    exact List.mem_filterMap.mpr ⟨row,List.mem_iff_getElem?.mpr ⟨_,atTyped⟩,
      direct_original_seat_is_computed_from_its_written_row scope real w
        ⟨r,d,v,hr,hi,hm,hd,hname,head,rank⟩ rfl⟩

private theorem rows_with_exact_shifted_ordinals_are_ordered
    {rows : List S3.TypedRow} (shift : Nat)
    (atIndex : ∀ i row, rows[i]? = some row → row.ordinal = shift+i) :
    rows.Pairwise (fun a b => a.ordinal < b.ordinal) := by
  induction rows generalizing shift with
  | nil => exact .nil
  | cons first rest ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro row mem
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
      have firstOrd := atIndex 0 first rfl
      have restOrd := atIndex (i+1) row (by simpa using hit)
      omega
    · apply ih (shift+1)
      intro i row got
      have later := atIndex (i+1) row (by simpa using got)
      omega

private theorem filtering_preserves_roster_ordinal_order
    (f : File) (c : Call) {rows : List S3.TypedRow}
    (ordered : rows.Pairwise (fun a b => a.ordinal < b.ordinal)) :
    (collect f c rows).Pairwise (fun a b => a.ordinal < b.ordinal) := by
  induction rows with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ordered
    have tail := ih rest
    unfold collect at tail ⊢
    simp only [List.filterMap_cons]
    cases seat : seatOf f c a with
    | none => exact tail
    | some s =>
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro t mt
      obtain ⟨row,mr,hit⟩ := List.mem_filterMap.mp mt
      rw [eligible_seat_preserves_its_typed_row_ordinal seat,
          eligible_seat_preserves_its_typed_row_ordinal hit]
      exact before row mr

theorem exact_typed_table_produces_strictly_ordered_physical_seats
    {f : File} {c : Call} {rows : List S3.TypedRow}
    (table : S3.ExactTable f rows) :
    (collect f c rows).Pairwise (fun a b => a.ordinal < b.ordinal) := by
  apply filtering_preserves_roster_ordinal_order
  apply rows_with_exact_shifted_ordinals_are_ordered 0
  intro j row got
  simpa using exact_typed_row_has_storage_ordinal table got

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
