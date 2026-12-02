import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereFrame580
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereModel579

/-! A positive same-tape composition with the old pending frame,
and a nondegenerate rival-frame regression. It does not select an
implementation, classify the child, or solve the recursive call. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.ActualFrames580
open Complete580 Frame580 RawHandoff578
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open SourceSupport502 (OriginalRequest502)

theorem same_tape_has_all_original_pending_frames
    {f : File} {q : Nat} {c : Call} {i : Nat} {n : String}
    (sc : SyntaxScope f) (hc : CallAt f q c) (root : RootRole f c i n) :
    ∃ t p s xs,
      Emit574.emit f q = some t ∧ ExactTape f q c t ∧
      Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
      Lower578.lower t = some s ∧ ExactStage f q c p s ∧ read t = some xs ∧
      withWrittenRoot p s = some (atWrittenRoot p s i) ∧
      ∀ x ∈ xs,
        let problem := atWrittenRoot p s i
        ∃ a : AuthoredBodyFrame393 problem.old.state.core problem.old.root,
          a.ordinal = x.parent.registryOrdinal ∧ a.decl.id = key x.parent.source ∧
          a.decl.requirements = [exactClause x] ∧
          frameWhereKids400 a = [provisionalChildRequest x] ∧
          OriginalRequest502 problem.old.state problem.old.root (provisionalChildRequest x) := by
  obtain ⟨t,xs,emitted,ht,r,valid⟩ := every_actual_source_has_exact_position_readback f q c sc hc
  obtain ⟨p,s,pl,ep,sl,es⟩ := Lower578.exact_lower_of_source sc hc ht
  refine ⟨t,p,s,xs,emitted,ht,pl,ep,sl,es,r,
    (old_source_context_after_unique_written_root ep es root).1,?_⟩
  intro x hx
  obtain ⟨a,whereOrd,nodeId,_,clause,_,single,child⟩ :=
    original_receipt_has_an_actual_frame sc ep es root ((valid x).mp hx)
  exact ⟨a,whereOrd,nodeId,clause,single,child⟩

theorem two_actual_rival_parents_have_distinct_frames_for_the_same_child :
    ∃ t p s,
      Emit574.emit twiceWhereFile 11 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      read t = some [firstRival,secondRival] ∧
      let problem := atWrittenRoot p s 5
      let child := provisionalChildRequest firstRival
      ∃ a b : AuthoredBodyFrame393 problem.old.state.core problem.old.root,
        a.ordinal = 2 ∧ b.ordinal = 4 ∧ a.decl.id = 22 ∧ b.decl.id = 25 ∧
        a.decl.requirements = [exactClause firstRival] ∧
        b.decl.requirements = [exactClause secondRival] ∧
        exactClause firstRival ≠ exactClause secondRival ∧
        frameWhereKids400 a = [child] ∧ frameWhereKids400 b = [child] := by
  have sc := twice_where_is_a_real_in_scope_input.1
  have hc := twice_where_is_a_real_in_scope_input.2
  obtain ⟨t,p,s,xs,em,_,lp,_,ls,_,readback,_,frames⟩ :=
    same_tape_has_all_original_pending_frames sc hc
      (show RootRole twiceWhereFile twiceWhereCall 5 "ShowPack" from rfl)
  have te : t = Emit574.emittedTape twiceWhereFile 11 := Option.some.inj em.symm
  have xr : xs = [firstRival,secondRival] := by
    rw [te] at readback
    exact Option.some.inj (readback.symm.trans same_child_path_retains_both_original_parent_ordinals.1)
  subst xs
  obtain ⟨a,ao,ai,ac,ak,_⟩ := frames firstRival List.mem_cons_self
  obtain ⟨b,bo,bi,bc,bk,_⟩ := frames secondRival (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨t,p,s,em,lp,ls,readback,a,b,ao,bo,ai,bi,ac,bc,?_,ak,bk⟩
  intro e
  have bad := congrArg GeneralDeclarations.Clause.id e
  change 269 = 439 at bad
  omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.ActualFrames580
