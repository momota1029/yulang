import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! The computational root roster forgets associated-output data, body
tokens and where requirements. It does not equate original sources;
that still requires the particular preparation and write receipts. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (key listKey)
open GeneralDeclarationPatterns (Pattern)

def roleMethodAt (f : File) (i : Nat) : Option String :=
  match atStmt f i with | some (.role r) => some r.method | _ => none

abbrev RowFootprint := Nat × Nat × Nat × List Pattern

def ordinaryRowFootprint (r : S3.TypedRow) : RowFootprint :=
  (r.source,r.ordinal,r.declaration.role,r.declaration.head)

def seatFromFootprint (f : File) (method : String)
    (v : RowFootprint) : Option Seat := do
  let i := v.2.2.1 - 16
  if key i != v.2.2.1 then none else do
    let m ← roleMethodAt f i
    let [.app outer [.var _]] := v.2.2.2 | none
    if m == method && outer == listKey then
      some ⟨i,v.1,v.2.1⟩
    else none

theorem seat_reads_only_the_ordinary_row_footprint (f : File) (c : Call)
    (r : S3.TypedRow) :
    seatOf f c r = seatFromFootprint f c.method (ordinaryRowFootprint r) := by
  unfold seatOf seatFromFootprint ordinaryRowFootprint roleMethodAt
  dsimp
  split
  · rfl
  · cases h : atStmt f (r.declaration.role-16) with
    | none => rfl
    | some st => cases st <;> rfl

theorem entire_roster_factors_through_the_ordinary_footprint
    (f : File) (c : Call) (rows : List S3.TypedRow) :
    collect f c rows =
      (rows.map ordinaryRowFootprint).filterMap (seatFromFootprint f c.method) := by
  simp only [collect,List.filterMap_map]
  congr 1
  funext row
  exact seat_reads_only_the_ordinary_row_footprint f c row

theorem changing_output_payloads_without_touching_ordinary_rows_preserves_roster
    {f : File} {c : Call} {rows rows' : List S3.TypedRow}
    (same : rows.map ordinaryRowFootprint = rows'.map ordinaryRowFootprint) :
    collect f c rows = collect f c rows' := by
  simp only [entire_roster_factors_through_the_ordinary_footprint,same]

theorem changing_call_operand_with_same_method_does_not_change_root_roster
    {f : File} {c c' : Call} {rows : List S3.TypedRow} (same : c.method = c'.method) :
    collect f c rows = collect f c' rows := by
  simp only [entire_roster_factors_through_the_ordinary_footprint,same]

theorem matching_role_methods_and_ordinary_rows_preserve_the_roster
    {f g : File} {c d : Call} {rows rows' : List S3.TypedRow}
    (methods : ∀ i, roleMethodAt f i = roleMethodAt g i)
    (callMethod : c.method = d.method)
    (rowFootprint : rows.map ordinaryRowFootprint = rows'.map ordinaryRowFootprint) :
    collect f c rows = collect g d rows' := by
  simp only [entire_roster_factors_through_the_ordinary_footprint,rowFootprint,callMethod]
  congr 1
  funext v
  simp only [seatFromFootprint,methods]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
