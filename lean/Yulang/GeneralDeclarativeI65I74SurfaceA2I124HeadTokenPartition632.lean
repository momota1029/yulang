import Yulang.GeneralDeclarativeI65I74SurfaceA2I124HeadScanner632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

private theorem scan_enclosed632 (pre mid post tail : List Char) (n : Nat) (word : List Char)
    (ws : List String) (preL : '(' ∉ pre) (preR : ')' ∉ pre)
    (postL : '(' ∉ post) (postR : ')' ∉ post)
    (consume : ∀ (tail : List Char) (depth : Nat) (seen : List Char) (slots : List String),
      fixedTrialHeadScan632 (mid ++ tail) depth seen slots =
        fixedTrialHeadScan632 tail depth (mid.reverse ++ seen) slots) :
    fixedTrialHeadScan632 (('(' :: (pre ++ mid ++ post ++ [')'])) ++ tail) n word ws =
      fixedTrialHeadScan632 tail n (('(' :: (pre ++ mid ++ post ++ [')'])).reverse ++ word) ws := by
  simp only [List.cons_append,List.append_assoc,List.singleton_append]
  rw [fixed_trial_scan_step632]
  simp only [ite_true]
  rw [trial_scan_straight632 pre _ (n+1) _ _ preL preR (Or.inl (by omega))]
  rw [consume]
  rw [trial_scan_straight632 post _ (n+1) _ _ postL postR (Or.inl (by omega))]
  rw [fixed_trial_scan_step632]
  simp only [show (')' : Char) ≠ '(' by decide,ite_false,ite_true,Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,Nat.add_sub_cancel,List.reverse_cons,List.reverse_append,
    List.append_assoc,List.singleton_append,List.nil_append,List.reverse_nil,List.cons_append]

/-- A lexical pattern is one head token at any starting depth. Its
interior spaces and nested record parentheses cannot split its original
position, and the continuation sees the original depth. -/
theorem trial_scan_authored_pat632 (p : Pat) (lex : p.lex = true) :
    ∀ (tail : List Char) (depth : Nat) (word : List Char) (ws : List String),
    fixedTrialHeadScan632 (p.emit.toList ++ tail) depth word ws =
      fixedTrialHeadScan632 tail depth (p.emit.toList.reverse ++ word) ws := by
  induction p with
  | var x =>
    have hx : identifier x = true := lex
    intro tail depth word ws
    apply trial_scan_straight632
    · change '(' ∉ ("'" ++ x).toList
      avoidChar623
    · change ')' ∉ ("'" ++ x).toList
      avoidChar623
    · right
      change ' ' ∉ ("'" ++ x).toList
      avoidChar623
  | nominal x =>
    have hx : identifier x = true := lex
    intro tail depth word ws
    apply trial_scan_straight632
    · exact identifier_avoids623 hx '(' (by decide)
    · exact identifier_avoids623 hx ')' (by decide)
    · exact Or.inr (identifier_avoids623 hx ' ' (by decide))
  | list p ih =>
    have spell : (Pat.list p).emit.toList = '(' :: ("list ".toList ++ p.emit.toList ++ [] ++ [')']) := by
      simp [Pat.emit,String.toList_append,List.append_assoc]
    intro tail depth word ws
    rw [spell]
    exact scan_enclosed632 _ _ [] tail depth word ws (by decide) (by decide)
      (by decide) (by decide) (ih lex)
  | record f p ih =>
    have ⟨hf,hp⟩ : identifier f = true ∧ p.lex = true := by simpa [Pat.lex] using lex
    let pre := "{" ++ f ++ ": "
    have spell : (Pat.record f p).emit.toList =
        '(' :: (pre.toList ++ p.emit.toList ++ ['}'] ++ [')']) := by
      simp [pre,Pat.emit,String.toList_append,List.append_assoc]
    intro tail depth word ws
    rw [spell]
    exact scan_enclosed632 pre.toList p.emit.toList ['}'] tail depth word ws
      (by dsimp [pre]; avoidChar623) (by dsimp [pre]; avoidChar623)
      (by decide) (by decide) (ih hp)

/-- Space-separated authored head patterns are recovered in order, not
just as an unordered set of admissible patterns. -/
theorem trial_head_order632 (ps : List Pat) (lex : ps.all Pat.lex = true)
    (ne : ps ≠ []) (acc : List String) :
    fixedTrialHeadScan632 (String.intercalate " " (ps.map Pat.emit)).toList 0 [] acc =
      some (acc.reverse ++ ps.map Pat.emit) := by
  induction ps generalizing acc with
  | nil => contradiction
  | cons p ps ih =>
    have ⟨pLex,psLex⟩ : p.lex = true ∧ ps.all Pat.lex = true := by simpa using lex
    cases ps with
    | nil =>
      simp only [List.map_cons,List.map_nil,String.intercalate_singleton]
      have run := trial_scan_authored_pat632 p pLex [] 0 [] acc
      rw [List.append_nil] at run
      rw [run,fixed_trial_scan_end632]
      simp
    | cons q qs =>
      simp only [List.map_cons,String.intercalate_cons_cons,String.toList_append,List.append_assoc]
      have stepTxt : " ".toList = [' '] := rfl
      rw [stepTxt,List.singleton_append,trial_scan_authored_pat632 p pLex,fixed_trial_scan_step632]
      simp only [show (' ' : Char) ≠ '(' by decide,show (' ' : Char) ≠ ')' by decide,
        ite_false,decide_true,Bool.and_self,ite_true,List.append_nil,List.reverse_reverse,
        String.ofList_toList]
      have h := ih psLex (by simp) (p.emit::acc)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons] at h
      exact h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
