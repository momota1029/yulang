import Yulang.GeneralDeclarativeI65I74G08GuardedOuterRival520

set_option maxHeartbeats 23000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 readGuardedSourceClash507 checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507)
open G06Scope498 (G06ConflictKey498 captureKey498)
open GeneralDeclarations (Declaration)

def readOriginalCenterTagClash520 (p : FullProblem) (d : Declaration) (key : G06ConflictKey498)
    (ordinal : Nat) : Option (OriginalCenterTagClash520 p d key) := do
  let ⟨raw,headAt⟩ ← originalListCell517 d.head key.headArgument
  let ⟨arg,exactArg⟩ ← originalListCell517 p.old.root.demand.arguments key.headArgument
  match written : normalizedOriginalCode520 p raw, observed : key.equation.right with
  | some (.variant expected writtenPayload),.variant found observedPayload =>
    if checked : (captureKey498 arg = key.originalArgument) ∧
        p.old.state.core.current.ordinary.equations[ordinal]? = some key.equation ∧
        (key.originalSite = arg.center ∧ key.equation.left = arg.center) ∧
        (key.expected = .variant expected ∧ key.found = .variant found) ∧ expected ≠ found then
      some ⟨raw,headAt,arg,exactArg,checked.1,ordinal,checked.2.1,checked.2.2.1,
        expected,writtenPayload,written,found,observedPayload,observed,checked.2.2.2.1,checked.2.2.2.2⟩
    else none
  | _,_ => none

theorem exact_literal_center_and_outer_tags_replay_at_the_same_equation_ordinal520
    {p : FullProblem} {d : Declaration} {key : G06ConflictKey498}
    (a : OriginalCenterTagClash520 p d key) :
    readOriginalCenterTagClash520 p d key a.sourceOrdinal = some a := by
  cases a with
  | mk raw headAt arg argAt same ord centerAt direct want code written found exp observed tags distinct =>
    unfold readOriginalCenterTagClash520
    simp only [original_list_cell_reifies_its_exact_position517 _ _ raw headAt,
      original_list_cell_reifies_its_exact_position517 _ _ arg argAt,bind,Option.bind]
    split
    next u v a b tr read =>
      rcases GeneralNominalCenteredHeadMatExpressions.Expr.variant.inj
        (Option.some.inj (tr.symm.trans written)) with ⟨rfl,rfl⟩
      rcases GeneralNominalCenteredHeadMatExpressions.Expr.variant.inj
        (read.symm.trans observed) with ⟨rfl,rfl⟩
      simp [same,centerAt,direct,tags,distinct]
    next different =>
      exact False.elim (different _ _ _ _ written observed)

structure GuardedOuterWire520 where
  key : G06ConflictKey498
  sourceOrdinal : Nat
  token : List Nat

def readGuardedOuterRival520 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration)
    (w : GuardedOuterWire520) : Option (GuardedOuterRival520 s i ord d) := do
  if seat : w.key.index = i ∧ w.key.ordinal = ord then
    if cert : readGuardedSourceClash507 s w.key w.token = true then
      let outer ← readOriginalCenterTagClash520 p d w.key w.sourceOrdinal
      some ⟨w.key,seat,(checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s ..).mp cert |>.1,outer⟩
    else none
  else none

def literalOuterWire520 {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (r : GuardedOuterRival520 s i ord d) : GuardedOuterWire520 :=
  ⟨r.key,r.outer.sourceOrdinal,[]⟩

theorem every_guarded_outer_rival_has_its_exact_same_center_wire520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (r : GuardedOuterRival520 s i ord d) :
    readGuardedOuterRival520 s i ord d (literalOuterWire520 r) = some r := by
  obtain ⟨key,seat,clash,outer⟩ := r
  have cert := (checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s key []).mpr
    ⟨clash,rfl⟩
  simp [readGuardedOuterRival520,literalOuterWire520,seat,cert,
    exact_literal_center_and_outer_tags_replay_at_the_same_equation_ordinal520 outer]

theorem an_accepted_outer_rival_wire_is_exactly_the_canonical_center_wire520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d} {w : GuardedOuterWire520}
    {r : GuardedOuterRival520 s i ord d} (read : readGuardedOuterRival520 s i ord d w = some r) :
    w = literalOuterWire520 r := by
  unfold readGuardedOuterRival520 at read
  split at read
  · split at read
    · rename_i passed
      have token := ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s ..).mp passed).2
      obtain ⟨outer,decoded,atEnd⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj atEnd
      have sameOrd : outer.sourceOrdinal = w.sourceOrdinal := by
        unfold readOriginalCenterTagClash520 at decoded
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp tail
        dsimp only at finish
        split at finish
        · split at finish
          · cases Option.some.inj finish
            rfl
          · contradiction
        · contradiction
      cases w
      simpa [literalOuterWire520,sameOrd] using token
    · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
