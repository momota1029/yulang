import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialBlockClean632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false

def trialRowLines632 : Row2 → List String
  | .legacy d => fixedLegacyLines632 d
  | .role r => r.header::roleBodyLines632 r
  | .impl d => d.header::implBodyLines632 d

theorem row_spells_trial_lines632 (r : Row2) : r.emit = String.intercalate "\n" (trialRowLines632 r) := by
  cases r with
  | legacy d => exact legacy_spells_lines632 d
  | role r => exact role_spells_lines632 r
  | impl d => exact impl_spells_lines632 d

theorem legacy_lines_ne632 (d : Decl629) : fixedLegacyLines632 d ≠ [] := by
  cases d with
  | enum n t =>
    change [(Decl629.enum n t).emit] ≠ []
    simp
  | role r =>
    change r.lines ≠ []
    simp [Role629.lines]
  | impl d =>
    change d.lines ≠ []
    simp [Impl629.lines]

theorem trial_row_lines_ne632 (r : Row2) : trialRowLines632 r ≠ [] := by
  cases r with
  | legacy d => exact legacy_lines_ne632 d
  | role r => simp [trialRowLines632]
  | impl d => simp [trialRowLines632]

theorem binary_lex_role632 (r : Role2) (lex : (Row2.role r).lex = true) :
    r.arity = 2 ∧ declLex (.role r.declaration) = true := by
  simpa only [Row2.lex,Bool.and_eq_true,beq_iff_eq] using lex

theorem trial_row_lines_clean632 (r : Row2) (lex : r.lex = true) :
    CleanLines623 (trialRowLines632 r) := by
  cases r with
  | legacy d => exact legacy_lines_clean632 d lex
  | role r =>
    have h := binary_lex_role632 r lex
    exact clean_binary_role_lines632 r h.1 h.2
  | impl d => exact clean_impl_lines632 d lex

theorem trial_row_block_clean632 (r : Row2) (lex : r.lex = true) :
    CleanBlock622 r.emit.toList := by
  rw [row_spells_trial_lines632 r]
  exact cleanBlock_of_lines623 _ (trial_row_lines_clean632 r lex)

theorem trial_row_split_lines632 (r : Row2) (lex : r.lex = true) :
    splitAll r.emit "\n" = trialRowLines632 r := by
  rw [row_spells_trial_lines632 r]
  exact split_lf_lines623 _ (trial_row_lines_ne632 r) (trial_row_lines_clean632 r lex)

theorem intercalate_tail_extends_head632 (head : String) (tail : List String) :
    ∃ rest, String.intercalate "\n" (head::tail) = head ++ rest := by
  cases tail with
  | nil => exact ⟨"",by simp⟩
  | cons y ys => exact ⟨"\n" ++ String.intercalate "\n" (y::ys),by simp [String.append_assoc]⟩

/-- Every emitted lexical row has the original kind tag and role/impl
header unambiguously at the first physical line. -/
theorem trial_row_head_shapes632 (r : Row2) :
    ∃ h tail, trialRowLines632 r = h::tail ∧
      ((r.emit).startsWith "role " = true ↔
        (match r with | .role _ | .legacy (.role _) => True | _ => False)) := by
  cases r with
  | legacy d =>
    cases d with
    | enum n t =>
      refine ⟨(Decl629.enum n t).emit,[],rfl,?_⟩
      have h : (Decl629.enum n t).emit.startsWith "role " = false := by
        change (Row.emit (.enum n t)).startsWith "role " = false
        simp only [Row.emit,String.append_assoc]
        exact starts_after_fixed_prefix623 "enum " "role " _ (by decide) (by rw [starts_reflect]; decide)
      simp only [Row2.emit,h,Bool.false_eq_true]
    | role r =>
      let rest := r.types.map typeLine ++ [r.signature] ++ r.defaultBody.toList.map bodyLine
      have ls : trialRowLines632 (.legacy (.role r)) = r.header::rest := by
        simp [trialRowLines632,show fixedLegacyLines632 (.role r) = r.lines from rfl,Role629.lines,
          rest,List.append_assoc]
      refine ⟨r.header,rest,ls,?_⟩
      rw [row_spells_trial_lines632,ls]
      obtain ⟨tail,ht⟩ := intercalate_tail_extends_head632 r.header rest
      rw [ht]
      simp only [Role629.header,String.append_assoc,starts_append623,iff_true]
    | impl d =>
      let rest := d.scopes.map Scope.emit ++ d.outputs.map outLine ++ d.body.toList.map bodyLine
      have ls : trialRowLines632 (.legacy (.impl d)) = d.header::rest := by
        simp [trialRowLines632,show fixedLegacyLines632 (.impl d) = d.lines from rfl,Impl629.lines,
          rest,List.append_assoc]
      refine ⟨d.header,rest,ls,?_⟩
      rw [row_spells_trial_lines632,ls]
      obtain ⟨tail,ht⟩ := intercalate_tail_extends_head632 d.header rest
      rw [ht]
      simp only [Impl629.header,String.append_assoc]
      rw [starts_after_fixed_prefix623 "impl " "role " _ (by decide) (by rw [starts_reflect]; decide)]
      simp
  | role r =>
    refine ⟨r.header,roleBodyLines632 r,rfl,?_⟩
    change r.emit.startsWith "role " = true ↔ True
    rw [role_spells_lines632]
    obtain ⟨tail,ht⟩ := intercalate_tail_extends_head632 r.header (roleBodyLines632 r)
    rw [ht]
    simp only [Role2.header,String.append_assoc,starts_append623,iff_true]
  | impl d =>
    refine ⟨d.header,implBodyLines632 d,rfl,?_⟩
    change d.emit.startsWith "role " = true ↔ False
    rw [impl_spells_lines632]
    obtain ⟨tail,ht⟩ := intercalate_tail_extends_head632 d.header (implBodyLines632 d)
    rw [ht]
    simp only [Impl2.header,String.append_assoc]
    rw [starts_after_fixed_prefix623 "impl " "role " _ (by decide) (by rw [starts_reflect]; decide)]
    simp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
