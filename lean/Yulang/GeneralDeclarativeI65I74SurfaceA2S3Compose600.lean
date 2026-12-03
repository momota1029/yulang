import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Positions600
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3CheckedDecl600
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Examples600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open S1 S1.File596

private theorem mapM_total {α β : Type} (g : α → Option β) (as : List α)
    (total : ∀ a ∈ as, ∃ b, g a = some b) : ∃ bs, as.mapM g = some bs := by
  induction as with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨b,hb⟩ := total a (by simp)
    obtain ⟨bs,hbs⟩ := ih (fun x m => total x (by simp [m]))
    exact ⟨b::bs,by simp [List.mapM_cons,hb,hbs]⟩

private theorem mapM_reads_position {α β : Type} (g : α → Option β)
    {as : List α} {bs : List β} (h : as.mapM g = some bs) :
    as.length = bs.length ∧ ∀ (j : Nat) a, as[j]? = some a → g a = bs[j]? := by
  induction as generalizing bs with
  | nil =>
    change some [] = some bs at h
    cases Option.some.inj h
    simp
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases x : g a with
    | none => simp [x] at h
    | some b =>
      cases y : as.mapM g with
      | none => simp [x,y] at h
      | some out =>
        have eq : b::out = bs := by simpa [x,y] using h
        subst bs
        obtain ⟨n,atPos⟩ := ih y
        refine ⟨by simp [n],?_⟩
        intro j v hr
        cases j with
        | zero =>
          have val : a = v := Option.some.inj hr
          subst v
          exact x
        | succ j => exact atPos j v hr

private theorem mapM_output_projection {α β γ : Type} (g : α → Option β)
    (pr : β → γ) (as : List α) :
    as.mapM (fun a => (g a).map pr) = (as.mapM g).map (List.map pr) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons,ih]
    cases g a <;> cases as.mapM g <;> rfl

theorem typed_rows_supply_exactly_the_I116_input_declarations {f : File}
    {rows : List TypedRow} (built : typedRows f = some rows) :
    (I116.authoredEntries f).mapM (typedDecl f) = some (rows.map TypedRow.declaration) := by
  have h := mapM_output_projection (emit f) TypedRow.declaration (I116.authoredEntries f)
  rw [←typedRows,built] at h
  have hl (a : Entry) : (emit f a).map TypedRow.declaration = typedDecl f a := by
    unfold emit
    cases typedDecl f a <;> rfl
  simpa only [hl,Option.map_some] using h

private theorem emit_written {f : File} {a : Entry}
    (scope : SyntaxScope f) (loc : f.rows[a.source]? = some ⟨a.span,.impl a.declaration⟩)
    (rank : a.ordinal = I116.priorImplCount f a.source) :
    ∃ row, emit f a = some row ∧ WrittenRow f a.source a.span a.declaration row := by
  cases a with
  | mk j i s d =>
    obtain ⟨td,got,exactD⟩ := typed_decl_is_total_at_every_original_impl (j := j) scope loc
    exact ⟨⟨i,j,s,td⟩,by simp [emit,got],rfl,rank,rfl,exactD⟩

theorem every_authored_file_produces_exact_typed_table {f : File} (scope : SyntaxScope f) :
    ∃ rows, typedRows f = some rows ∧ ExactTable f rows := by
  obtain ⟨rows,run⟩ := mapM_total (emit f) (I116.authoredEntries f) (by
    intro a m
    obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨loc,jRank,aRank⟩ := typed_input_roster_has_only_real_original_positions pos
    obtain ⟨row,hit,_⟩ := emit_written scope loc (aRank.trans jRank)
    exact ⟨row,hit⟩)
  change typedRows f = some rows at run
  obtain ⟨len,get⟩ := mapM_reads_position (emit f) run
  have backward : ∀ j row, rows[j]? = some row →
      ∃ i s d, f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt) ∧
        j = I116.priorImplCount f i ∧ WrittenRow f i s d row := by
    intro j row has
    have small := (List.getElem?_eq_some_iff.mp has).1
    have bounds : j < (I116.authoredEntries f).length := by omega
    cases pos : (I116.authoredEntries f)[j]? with
    | none => exact False.elim (Nat.not_le_of_lt bounds (List.getElem?_eq_none_iff.mp pos))
    | some a =>
      obtain ⟨loc,jRank,aRank⟩ := typed_input_roster_has_only_real_original_positions pos
      obtain ⟨other,hit,origin⟩ := emit_written scope loc (aRank.trans jRank)
      have eq : other = row := Option.some.inj (hit.symm.trans ((get j a pos).trans has))
      exact ⟨a.source,a.span,a.declaration,loc,jRank,eq ▸ origin⟩
  refine ⟨rows,run,⟨len.symm.trans (written_impls_have_no_slack_entries f),?_,backward,
    ?_,typed_rows_supply_exactly_the_I116_input_declarations run⟩⟩
  · intro i s d loc
    have pos := written_impl_is_at_its_preceding_impl_count loc
    obtain ⟨row,hit,written⟩ := emit_written scope loc (rfl :
      (⟨I116.priorImplCount f i,i,s,d⟩ : Entry).ordinal = I116.priorImplCount f i)
    exact ⟨row,(get _ _ pos).symm.trans hit,written⟩
  · intro row hm
    obtain ⟨j,x⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨i,s,d,loc,_,w⟩ := backward j row x
    exact original_schema_implies_all_declaration_checks scope loc w.2.2.2

theorem unchanged_scoped_s3_original_declaration_lowering_holds :
    ScopedS3OriginalDeclarationLowering600 := by
  intro b f auth
  obtain ⟨rows,get,exactRows⟩ := every_authored_file_produces_exact_typed_table auth.2.1
  refine ⟨rows,?_,exactRows⟩
  unfold lowerOriginal
  rw [(original_file_decoder_iff_actual_written_file _ _).mpr auth]
  exact get

theorem actual_seed_and_literal_mismatch_both_have_the_certified_S3_table :
    (∃ rows, lowerOriginal Actual.positive.text.toByteArray = some rows ∧
      ExactTable Actual.positive rows ∧
      ∃ row, rows[2]? = some row ∧ row.declaration.outputNames = [24]) ∧
    (∃ rows, lowerOriginal Actual.wrongAzure.text.toByteArray = some rows ∧
      ExactTable Actual.wrongAzure rows ∧
      ∃ row, rows[2]? = some row ∧ row.declaration.outputNames = []) :=
  Examples.fixed_goal_applies_to_real_seed_and_wrong_expected_output
    unchanged_scoped_s3_original_declaration_lowering_holds

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
