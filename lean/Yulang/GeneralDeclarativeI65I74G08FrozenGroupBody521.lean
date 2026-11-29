import Yulang.GeneralDeclarativeI65I74G08OrderedFrozenGroups521

set_option maxHeartbeats 44000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 appendExactRows509 OriginalForestAddressed509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

structure BodyFromFrozenGroups521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis : Nat) (reports : List FrozenGroupReport521) where
  nonempty : 0 < reports.length
  argumentCount : reports.length = p.old.root.demand.arguments.length
  headCount : reports.length = f.decl.head.length
  tape : OrderedFrozenGroups521 s f vis 0 reports
  body : LiteralG08Body518 p.old.state p.old.root
  exactFrame : body.frame = f

/-- This adapter checks an independently chosen physical frame. It is
not a resolver, and has no judgement about unselected rivals. -/
def readBodyFromFrozenGroups521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (identified : f.decl.Identified)
    (vis : Nat) (wires : List FrozenGroupWire521) :
    Option (BodyFromFrozenGroups521 s f vis (wires.map Prod.fst)) := do
  if counts : 0 < wires.length ∧ wires.length = p.old.root.demand.arguments.length ∧
      wires.length = f.decl.head.length then
    let groups ← readOrderedFrozenGroups521 s f vis 0 wires
    match seen : readLiteralG08Body518 f identified with
    | none => none
    | some body => some ⟨by simpa using counts.1,by simpa using counts.2.1,by simpa using counts.2.2,
        groups,body,(the_body_reader_preserves_original_frame_and_where_requests518 f identified body seen).1⟩
  else none

def checkFrozenGroupBodyReport521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (identified : f.decl.Identified)
    (vis : Nat) (wires : List FrozenGroupWire521) (children : ReadActualEvents509 p)
    (r : Checker408.Result) (fc : ForestCode509) : Bool :=
  match readBodyFromFrozenGroups521 s f identified vis wires with
  | none => false
  | some b => checkPlainRootWithOriginalWhere518 children b.body r fc

theorem checked_frozen_group_report_keeps_every_actual_argument_and_original_where_B6_postfit521
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (identified : f.decl.Identified)
    (vis : Nat) (wires : List FrozenGroupWire521) (children : ReadActualEvents509 p)
    (r : Checker408.Result) (fc : ForestCode509)
    (read : checkFrozenGroupBodyReport521 s f identified vis wires children r fc = true) :
    ∃ (b : BodyFromFrozenGroups521 s f vis (wires.map Prod.fst)) (kids : BuiltForest509 p b.body.kids),
      readBodyFromFrozenGroups521 s f identified vis wires = some b ∧
      OriginalForestAddressed509 children kids.2 ∧
      r.tree = dictionaryTree (literalPlainRootDictionary518 b.body kids) ∧
      r.verdict = .selected (literalPlainRootDictionary518 b.body kids) ∧
      r.writes = literalPlainRootWrites518 b.body kids ∧
      G08LiteralAttachment521 f b.body kids ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b.body kids)).state m →
        ∀ i : Fin p.old.root.demand.arguments.length,
          ∃ report : FrozenGroupReport521, (wires.map Prod.fst)[i.val]? = some report ∧
            ∃ a : G08GroupAtFrame521 s f vis i.val report, GroupAtFrameMeaning521 a m := by
  cases body : readBodyFromFrozenGroups521 s f identified vis wires with
  | none => simp [checkFrozenGroupBodyReport521,body] at read
  | some b =>
    obtain ⟨_,kids,atKids,tree,pick,writes⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b.body r).mp
        ⟨fc,by simpa [checkFrozenGroupBodyReport521,body] using read⟩
    refine ⟨b,kids,rfl,atKids,tree,pick,writes,?_,?_⟩
    · have reflects := the_given_original_body_and_actual_where_forest_keep_every_original_output_ordinal_and_postfit521
        b.body kids
      rw [b.exactFrame] at reflects
      exact reflects
    · intro m fit i
      have prior := (every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518
        b.body kids m fit).1
      have inside : i.val < (wires.map Prod.fst).length := b.argumentCount.symm ▸ i.isLt
      let report := (wires.map Prod.fst)[i.val]'inside
      have atReport : (wires.map Prod.fst)[i.val]? = some report := List.getElem?_eq_getElem inside
      have meaning :=
        every_independently_read_argument_from_the_mixed_group_tape_has_original_meaning_in_an_old_fit521
          b.tape m prior.1 i.val atReport
      exact ⟨report,atReport,Nat.zero_add i.val ▸ meaning⟩

theorem an_independent_complete_frozen_group_tape_and_literal_where_report_have_finite_joint_packets521
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (identified : f.decl.Identified)
    (vis : Nat) (reports : List FrozenGroupReport521) (children : ReadActualEvents509 p)
    (r : Checker408.Result) (b : BodyFromFrozenGroups521 s f vis reports)
    (initial : ExactPlainRootWithOriginalWhere518 children b.body r) :
    ∃ wires fc, wires.map Prod.fst = reports ∧
      checkFrozenGroupBodyReport521 s f identified vis wires children r fc = true := by
  obtain ⟨wires,original,has⟩ := independently_attached_groups_admit_finite_packets_in_their_complete_written_argument_order521 b.tape
  obtain ⟨tape,seen⟩ := Option.isSome_iff_exists.mp has
  have counts : 0 < wires.length ∧ wires.length = p.old.root.demand.arguments.length ∧
      wires.length = f.decl.head.length := by
    have same := congrArg List.length original
    simp only [List.length_map] at same
    exact ⟨same.symm ▸ b.nonempty,same.trans b.argumentCount,same.trans b.headCount⟩
  have reads : readLiteralG08Body518 f identified = some b.body := by
    simpa only [b.exactFrame] using each_genuine_body_replays_the_old_typed_atlas_without_an_output_witness518 b.body
  obtain ⟨code,checked⟩ :=
    (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b.body r).mpr initial
  refine ⟨wires,code,original,?_⟩
  unfold checkFrozenGroupBodyReport521
  have body : ∃ a, readBodyFromFrozenGroups521 s f identified vis wires = some a ∧ a.body = b.body := by
    unfold readBodyFromFrozenGroups521
    simp only [dite_eq_left counts,seen,bind,Option.bind]
    split
    · rename_i no
      rw [reads] at no
      cases no
    · rename_i actual h
      exact ⟨_,rfl,Option.some.inj (h.symm.trans reads)⟩
  obtain ⟨a,ran,unchanged⟩ := body
  simpa [ran,unchanged] using checked

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
