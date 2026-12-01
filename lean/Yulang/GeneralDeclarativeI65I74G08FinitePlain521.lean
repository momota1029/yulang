import Yulang.GeneralDeclarativeI65I74G08FixedGoal521

set_option maxHeartbeats 29000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open PlainMerged416 (variantRow416 originX6)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (visible)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def readPlainSourceWithoutLiteralJoin521 (p : FullProblem) (s : SourceLedger502 p) (r : G08PlainReport521)
    (whole : Capture) (originOrdinal : Nat) : Option (G08PlainSource521 p s r) := do
  if raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false then
    match seat : rosterCell485 p r.visible with
    | none => none
    | some (ord,d) =>
      if sameOrd : ord = r.localReport.declaration then
        let ⟨arg,actual⟩ ← originalListCell517 p.old.root.demand.arguments r.localReport.argument
        let ⟨pat,literal⟩ ← originalListCell517 d.head r.localReport.argument
        match wrote : readPlainTagTree517 r.localReport.tag pat with
        | none => none
        | some tree =>
          let ⟨origin,present⟩ ← originalListCell517 p.old.state.core.origins originOrdinal
          let rows := p.old.state.core.current.ordinary.equations
          let supported := GeneralDeclarativeWitnessOrigins350.visible s.table
          let tag := r.localReport.tag
          if exact : 2 ≤ tree.binders.length ∧ origin.slot = arg.center ∧
              originalOrdinaryTagEq517 origin.endpoint tag whole.center = true ∧ origin.issuer = r.localReport.issuer ∧
              variantRow416 arg.lower tag whole.lower ∈ supported ∧
              variantRow416 arg.center tag whole.center ∈ rows ∧
              variantRow416 arg.upper tag whole.upper ∈ supported ∧
              r.localReport.copies = writtenCopies517 tree whole then
            some ⟨d,sameOrd ▸ (roster_cell_reads_exactly_its_two_original_slots485 ..).mp seat,
              tree,literal.trans ((a_plain_group_is_read_exactly_when_its_actual_authored_syntax_matches517 ..).mp wrote
                |> congrArg some),exact.1,arg,actual,whole,origin,List.mem_of_getElem? present,
              exact.2.1,(original_ordinary_tag_exact517 ..).mp exact.2.2.1,exact.2.2.2.1,
              (s.visible _).mp exact.2.2.2.2.1,exact.2.2.2.2.2.1,
              (s.visible _).mp exact.2.2.2.2.2.2.1,exact.2.2.2.2.2.2.2,
              fun cyc => Bool.noConfusion (raw.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cyc))⟩
          else none
      else none
  else none

def checkFinitePlain521 (p : FullProblem) (s : SourceLedger502 p) (r : G08PlainReport521)
    (words : List Nat) : Bool :=
  match words with
  | [l,c,h,origin] => (readPlainSourceWithoutLiteralJoin521 p s r ⟨l,c,h⟩ origin).isSome
  | _ => false

theorem an_original_plain_judgment_replays_its_unchanged_whole_receipt_without_a_join_row521
    {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (originOrdinal : Nat)
    (atOrigin : p.old.state.core.origins[originOrdinal]? = some j.origin) :
    readPlainSourceWithoutLiteralJoin521 p s r j.whole originOrdinal = some j := by
  have root : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
    Bool.eq_false_iff.mpr fun cyc => j.rawSafe ((check_raw_demand_cycle_exact496 ..).mp cyc)
  have roster := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat
  have candidate := original_list_cell_reifies_its_exact_position517 _ _ _ j.headAt
  have arg := original_list_cell_reifies_its_exact_position517 _ _ _ j.actual
  have fromOrigin := original_list_cell_reifies_its_exact_position517 _ _ _ atOrigin
  have tree := reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517 r.localReport.tag j.written
  have endpoint := (original_ordinary_tag_exact517 ..).mpr j.endpoint
  have lower := (s.visible _).mpr j.lower
  have upper := (s.visible _).mpr j.upper
  unfold readPlainSourceWithoutLiteralJoin521
  rw [dite_eq_left root]
  split
  · rename_i none
    rw [roster] at none
    cases none
  · rename_i ord d there
    rcases Prod.mk.inj (Option.some.inj (there.symm.trans roster)) with ⟨rfl,rfl⟩
    simp only [dite_true,arg,candidate,bind,Option.bind]
    split
    · rename_i none
      rw [tree] at none
      cases none
    · rename_i actualTree read
      have same := Option.some.inj (read.symm.trans tree)
      subst actualTree
      cases j
      simp_all


theorem the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521
    (p : FullProblem) (s : SourceLedger502 p) (r : G08PlainReport521) :
    (∃ w, checkFinitePlain521 p s r w = true) ↔ Nonempty (G08PlainSource521 p s r) := by
  constructor
  · rintro ⟨numbers,yes⟩
    rcases numbers with _|⟨a,_|⟨b,_|⟨c,_|⟨orig,_|⟨x,xs⟩⟩⟩⟩⟩ <;>
      simp [checkFinitePlain521] at yes
    exact ⟨(readPlainSourceWithoutLiteralJoin521 p s r ⟨a,b,c⟩ orig).get yes⟩
  · rintro ⟨j⟩
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp j.originPresent
    exact ⟨[j.whole.lower,j.whole.center,j.whole.upper,i],by
      simp [checkFinitePlain521,an_original_plain_judgment_replays_its_unchanged_whole_receipt_without_a_join_row521 j i read]⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
