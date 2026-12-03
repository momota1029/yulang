import Yulang.GeneralDeclarativeI65I74SurfaceA2S3S2Link600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Controls
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Span Located key)
open S1 S1.File596 S1.Frame597
open GeneralDeclarations (OutputBinder)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def noCall : File := fileOf ((rows (.outVar "r") (.outVar "r") seedCall).take 10)

theorem declarations_need_no_call_or_prewrite_prefix :
    (∀ q c, ¬ CallAt noCall q c) ∧
    ∃ rs, lowerOriginal noCall.text.toByteArray = some rs ∧ ExactTable noCall rs :=
  ⟨by
    intro q c h
    unfold CallAt atStmt at h
    obtain ⟨row,atRow,tag⟩ := Option.map_eq_some_iff.mp h
    have all : noCall.rows.all (fun r => match r.value with | .call _ => false | _ => true) = true := by
      decide
    have ok := List.all_eq_true.mp all row (List.mem_iff_getElem?.mpr ⟨q,atRow⟩)
    simp [tag] at ok,
    unchanged_scoped_s3_original_declaration_lowering_holds _ _
      (authored_scope_has_exact_range ((syntaxScope_fileOf_iff_grammar _).mpr (by decide)))⟩

private theorem lower_direct (f : File) (s : SyntaxScope f) :
    lowerOriginal f.text.toByteArray = typedRows f := by
  unfold lowerOriginal
  rw [(original_file_decoder_iff_actual_written_file _ _).mpr (authored_scope_has_exact_range s)]
  rfl

theorem spare_no_impl_has_no_extra_declaration_but_both_real_impls_remain_visible :
    lowerOriginal I116.Examples.noImpl.text.toByteArray = lowerOriginal positive.text.toByteArray ∧
    (lowerOriginal I116.Examples.wrongHead.text.toByteArray).map (List.map fun r => (r.source,r.declaration.role)) =
        some [(5,20),(6,20),(7,20),(9,24),(12,27)] ∧
    (lowerOriginal I116.Examples.rightHead.text.toByteArray).map (List.map fun r => (r.source,r.declaration.role)) =
        some [(5,20),(6,20),(7,20),(9,24),(12,27)] := by
  rw [lower_direct _ I116.Examples.spare_controls_well_scoped.1,
    lower_direct _ I116.Examples.spare_controls_well_scoped.2.1,
    lower_direct _ I116.Examples.spare_controls_well_scoped.2.2,
    lower_direct _ positive_actual_canonical_grammar]
  exact ⟨rfl,rfl,rfl⟩

def twinMark (row : TypedRow) : Nat × Nat × List OutputBinder :=
  (row.source,row.declaration.id,row.declaration.outputBinders)

theorem genuine_repeated_where_binders_keep_two_distinct_producers :
    (lowerOriginal actualTwinText.toByteArray).map (List.map twinMark) =
       some [(5,21,[]),(6,22,[]),(7,23,[⟨24,297,319⟩]),(8,24,[⟨25,396,418⟩]),(10,26,[])] := by
  rw [genuine_fixture_original_text,lower_direct _
    genuine_fixture_supplies_every_s1_premise.1.2.1]
  rfl

/-- A physical producer key is not a global ordinary type variable.
This actual same-number control deliberately preserves the inequality of
the declaration owners; the two coordinate spaces must not be merged. -/
theorem genuine_adjacent_row_id_can_equal_the_previous_local_binder :
    ∃ rs a b, lowerOriginal actualTwinText.toByteArray = some rs ∧
      ExactTable twinReferenceFile rs ∧
      rs[2]? = some a ∧ rs[3]? = some b ∧
      a.source = 7 ∧ b.source = 8 ∧
      a.declaration.outputNames = [b.declaration.id] := by
  obtain ⟨rs,known,exactT⟩ := unchanged_scoped_s3_original_declaration_lowering_holds _ _
    genuine_fixture_supplies_every_s1_premise.1
  have fields := genuine_repeated_where_binders_keep_two_distinct_producers
  rw [known] at fields
  have data := Option.some.inj fields
  have da := congrArg (fun x : List (Nat × Nat × List OutputBinder) => x[2]?) data
  have db := congrArg (fun x : List (Nat × Nat × List OutputBinder) => x[3]?) data
  rw [List.getElem?_map] at da db
  obtain ⟨a,aa,ha⟩ := Option.map_eq_some_iff.mp da
  obtain ⟨b,bb,hb⟩ := Option.map_eq_some_iff.mp db
  have i := congrArg Prod.fst ha
  have j := congrArg Prod.fst hb
  have binds := congrArg (fun x => x.2.2) ha
  have bid := congrArg (fun x => x.2.1) hb
  refine ⟨rs,a,b,known,exactT,aa,bb,i,j,?_⟩
  simp [GeneralDeclarations.Declaration.outputNames,show a.declaration.outputBinders = _ from binds,
    show b.declaration.id = 24 from bid]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Controls
