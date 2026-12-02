import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereGoal583

/-! Both actual source fixtures reach exactly the C583 goal's complete
input. The goal itself is not assumed in production nor closed in its
freeze cycle. The theorem takes it merely to typecheck the promised use. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575 S3.NominalWhere579
open CommonRoleGraphBisimulation (RegularAt)

theorem real_show_pack_where_receipt_covers_the_real_recursive_point :
    Original thirdFile 10 thirdCall seedReceipt := by
  obtain ⟨t,rs,em,_,readRs,exactRs⟩ :=
    Complete580.every_actual_source_has_exact_position_readback
      thirdFile 10 thirdCall third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2
  have et : t = Emit574.emittedTape thirdFile 10 :=
    Option.some.inj (em.symm.trans (show Emit574.emit thirdFile 10 =
      some (Emit574.emittedTape thirdFile 10) from rfl))
  subst t
  have er : rs = [seedReceipt] :=
    Option.some.inj (readRs.symm.trans three_original_sources_erase_no_pending_where.2.2)
  exact (exactRs _).mp (er ▸ List.mem_cons_self)

theorem real_keep_has_no_original_literal_where_probe (x : Receipt) :
    ¬ Original captureFile 10 captureCall x := by
  obtain ⟨t,rs,em,_,readRs,exactRs⟩ :=
    Complete580.every_actual_source_has_exact_position_readback
      captureFile 10 captureCall capture_scope capture_call
  have et : t = Emit574.emittedTape captureFile 10 :=
    Option.some.inj (em.symm.trans (show Emit574.emit captureFile 10 =
      some (Emit574.emittedTape captureFile 10) from rfl))
  subst t
  have er : rs = [] :=
    Option.some.inj (readRs.symm.trans three_original_sources_erase_no_pending_where.2.1)
  intro bad
  exact List.not_mem_nil (er ▸ (exactRs _).mpr bad)

theorem real_show_and_keep_apply_the_entire_fixed_solved_where_goal
    (target : SurfaceSolvedWhereGoal583) :
    ∃ (scan : Tape → Option (ValueComponent × List Probe)) (a : ValueComponent) (h : Probe),
      scan (Emit574.emittedTape thirdFile 10) = some (a,[h]) ∧
      scan (Emit574.emittedTape captureFile 10) = some (a,[]) ∧
      h.receipt = seedReceipt ∧ h.fromSlot = 43 ∧ h.targetSlot = 36 ∧
      h.field = labelKey "next" ∧ h.fromSlot ≠ h.targetSlot := by
  obtain ⟨scan,all⟩ := target
  obtain ⟨scS,caS,emS,inS⟩ := actual_show_pack_supplies_all_regular_input_premises
  obtain ⟨scK,caK,emK,inK⟩ := actual_keep_supplies_all_regular_input_premises
  obtain ⟨a,s,ps,gotS,_,ar,ah,ai,af,_,prS,exactS⟩ := all _ _ _ _ _ _ scS caS emS inS
  obtain ⟨b,k,pk,gotK,_,br,bh,bi,bf,_,prK,_⟩ := all _ _ _ _ _ _ scK caK emK inK
  have same : b = a := by
    have er : b.retSlot = a.retSlot := br.trans ar.symm
    have eh : b.rhsSlot = a.rhsSlot := bh.trans ah.symm
    have ei : b.itemSlot = a.itemSlot := bi.trans ai.symm
    have ef : b.nextLabel = a.nextLabel := bf.trans af.symm
    cases a
    cases b
    simp_all
  subst b
  have keepEmpty : pk = [] := by
    have expect := Option.some.inj (prK.symm.trans three_original_sources_erase_no_pending_where.2.1)
    exact List.map_eq_nil_iff.mp expect
  subst pk
  have showOne : ps.map Probe.receipt = [seedReceipt] :=
    Option.some.inj (prS.symm.trans three_original_sources_erase_no_pending_where.2.2)
  cases ps with
  | nil => contradiction
  | cons h hs =>
    obtain ⟨rr,rest⟩ := List.cons.inj showOne
    have noTail : hs = [] := List.map_eq_nil_iff.mp rest
    subst hs
    obtain ⟨_,_,fromItem,field,targetSlot,ne,_,_,_,_,_,_⟩ :=
      (exactS h).mp List.mem_cons_self
    exact ⟨scan,a,h,gotS,gotK,rr,fromItem.trans ai, targetSlot.trans ar,field.trans af,ne⟩

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
