import Yulang.GeneralDeclarativeI65I74ResidualNamedReceipt508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarations (Clause)
open G06Scope498 (WhereTapeEntry507 originalIndexedBoundTable506 findWhereTapeEntryOn507
  originalFrameChildAt507 where_tape_entry_exists_exactly_for_original_arguments507
  exact_frame_child_at_every_original_clause507)

def locateResidualWhereUse508 {p : FullProblem} (a : OriginalResidualSite508 p)
    (i j : Nat) : Option (OriginalResidualUse508 a) := do
  if clauseSeen : (a.frame.decl.requirements[i]?).isSome then
    let cl := (a.frame.decl.requirements[i]?).get clauseSeen
    if patternSeen : (cl.arguments[j]?).isSome then
      let pat := (cl.arguments[j]?).get patternSeen
      if captures : a.binder ∈ (normalize pat).variables then
        let child := originalFrameChildAt507 a.frame i cl
        if argSeen : (child.demand.arguments[j]?).isSome then
          let arg := (child.demand.arguments[j]?).get argSeen
          some ⟨i,cl,(Option.some_get clauseSeen).symm,j,pat,(Option.some_get patternSeen).symm,captures,
            child,exact_frame_child_at_every_original_clause507 a.frame i (Option.some_get clauseSeen).symm,
            arg,(Option.some_get argSeen).symm⟩
        else none
      else none
    else none
  else none

theorem locate_residual_where_use_preserves_the_whole_actual_use508
    {p : FullProblem} {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a) :
    locateResidualWhereUse508 a u.clauseIndex u.argumentIndex = some u := by
  cases u with
  | mk i cl clAt j pat patAt bound child childAt arg argAt =>
    have same := Option.some.inj
      (childAt.symm.trans (exact_frame_child_at_every_original_clause507 a.frame i clAt))
    subst child
    simp [locateResidualWhereUse508,clAt,patAt,bound,argAt]

def originalWhereReadBit508 {p : FullProblem} {a : OriginalResidualSite508 p}
    (u : OriginalResidualUse508 a) : Bool :=
  (findWhereTapeEntryOn507 a.frame
    (originalIndexedBoundTable506 p.old.state.core.current.ordinary) (u.clause,u.clauseIndex)).isSome

theorem where_replay_uses_the_checked_whole_original_child_argument_list508
    {p : FullProblem} {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a) :
    originalWhereReadBit508 u = true ↔ G07WhereInputs508 u := by
  have same := Option.some.inj
    (u.childAt.symm.trans (exact_frame_child_at_every_original_clause507 a.frame u.clauseIndex u.clauseAt))
  unfold originalWhereReadBit508 G07WhereInputs508
  rw [same]
  exact where_tape_entry_exists_exactly_for_original_arguments507 a.frame u.clauseIndex u.clause

/-- A checked named split supplies the already written child. It does
not pick a parent candidate or a child dictionary. -/
def checkNamedWhere508 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (k : G07UseKey508)
    (w : NamedPaths508) : Bool :=
  match locateResidualWhereUse508 a k.clauseOrdinal k.argumentOrdinal with
  | none => false
  | some u => decide (u.key = k) && (originalWhereReadBit508 u && checkNamedPaths508 s a lo hi w)

theorem exact_named_where_receipt_targets_the_same_original_child508 {p : FullProblem}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (k : G07UseKey508) :
    (∃ w, checkNamedWhere508 s a lo hi k w = true) ↔
      OriginalNamedSubtraction508 s a lo hi ∧
      ∃ u : OriginalResidualUse508 a, u.key = k ∧ G07WhereInputs508 u := by
  constructor
  · rintro ⟨w,tested⟩
    cases seen : locateResidualWhereUse508 a k.clauseOrdinal k.argumentOrdinal with
    | none => simp [checkNamedWhere508,seen] at tested
    | some u =>
      simp only [checkNamedWhere508,seen,Bool.and_eq_true,decide_eq_true_eq] at tested
      exact ⟨(the_three_named_split_receipts_check_the_original_residual_name508 ..).mp ⟨w,tested.2.2⟩,
        u,tested.1,(where_replay_uses_the_checked_whole_original_child_argument_list508 u).mp tested.2.1⟩
  · rintro ⟨named,u,rfl,read⟩
    obtain ⟨w,checked⟩ := (the_three_named_split_receipts_check_the_original_residual_name508 ..).mpr named
    refine ⟨w,?_⟩
    have atUse : locateResidualWhereUse508 a u.key.clauseOrdinal u.key.argumentOrdinal = some u :=
      locate_residual_where_use_preserves_the_whole_actual_use508 u
    simp [checkNamedWhere508,atUse,checked,
      (where_replay_uses_the_checked_whole_original_child_argument_list508 u).mpr read]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
