import Yulang.GeneralDeclarativeI65I74G06DispatchEnvelope499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

def G06OriginalHeadSpan499 {p : FullProblem} (a : G06OriginalSite498 p) : Prop :=
  All₂ (DeepHead p.old.state.core a.frame.input) p.old.root.demand.arguments a.frame.decl.head

def G06OriginalWhereSpan499 {p : FullProblem} (a : G06OriginalSite498 p) : Prop :=
  let cur := p.old.state.core.current
  All₂ (WhereArg cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.names.input)
    a.child.demand.arguments a.clause.arguments

def G06ReadComponentExact499 {p : FullProblem} (allow : G06FrameAuthority498 p)
    (read : G06ReadCorrelation498 p) (meaning : G06OriginalSite498 p → Prop) : Prop :=
  ∀ a, allow a → ((∃ token, read a token = true) ↔ meaning a)

def encodeG06SourcePacket499 (head whereToken : List Nat) : List Nat :=
  head.length :: head ++ whereToken

def splitG06SourcePacket499 : List Nat → Option (List Nat × List Nat)
  | n :: body => if n ≤ body.length then some (body.take n,body.drop n) else none
  | [] => none

theorem original_g06_packet_replays_exactly_both_subtokens499
    (head whereToken : List Nat) :
    splitG06SourcePacket499 (encodeG06SourcePacket499 head whereToken) = some (head,whereToken) := by
  simp [splitG06SourcePacket499,encodeG06SourcePacket499]

theorem original_g06_packet_rejects_a_truncated_head_receipt499
    (n : Nat) (body : List Nat) (short : body.length < n) :
    splitG06SourcePacket499 (n :: body) = none := by
  simp [splitG06SourcePacket499,short]

def checkOriginalG06Binder499 {p : FullProblem} (a : G06OriginalSite498 p) : Bool :=
  decide (captureKey498 (a.frame.names.input a.binder) = captureKey498 (a.frame.input a.binder))

theorem original_g06_binder_check_keeps_all_three_capture_names499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    checkOriginalG06Binder499 a = true ↔ a.frame.names.input a.binder = a.frame.input a.binder := by
  simp only [checkOriginalG06Binder499,decide_eq_true_eq]
  generalize u : a.frame.names.input a.binder = x
  generalize v : a.frame.input a.binder = y
  cases x
  cases y
  simp [captureKey498]

def checkG06SourcePacket499 {p : FullProblem}
    (head whereSpan : G06ReadCorrelation498 p)
    (a : G06OriginalSite498 p) (packet : List Nat) : Bool :=
  match splitG06SourcePacket499 packet with
  | none => false
  | some (headToken,whereToken) =>
      checkOriginalG06Binder499 a && (head a headToken && whereSpan a whereToken)

theorem independently_exact_head_and_where_packets_supply_g06_correlation499
    {p : FullProblem} {allow : G06FrameAuthority498 p}
    {head whereSpan : G06ReadCorrelation498 p}
    (headExact : G06ReadComponentExact499 allow head G06OriginalHeadSpan499)
    (whereExact : G06ReadComponentExact499 allow whereSpan G06OriginalWhereSpan499) :
    G06CorrelationInputExact498 allow (checkG06SourcePacket499 head whereSpan) := by
  constructor
  · intro a token authorized yes
    cases read : splitG06SourcePacket499 token with
    | none => simp [checkG06SourcePacket499,read] at yes
    | some pair =>
      obtain ⟨h,w⟩ := pair
      simp only [checkG06SourcePacket499,read,Bool.and_eq_true] at yes
      exact ⟨(original_g06_binder_check_keeps_all_three_capture_names499 a).mp yes.1,
        (headExact a authorized).mp ⟨h,yes.2.1⟩,
        (whereExact a authorized).mp ⟨w,yes.2.2⟩⟩
  · intro a authorized actual
    obtain ⟨h,headOk⟩ := (headExact a authorized).mpr actual.2.1
    obtain ⟨w,whereOk⟩ := (whereExact a authorized).mpr actual.2.2
    have binderOk := (original_g06_binder_check_keeps_all_three_capture_names499 a).mpr actual.1
    exact ⟨encodeG06SourcePacket499 h w,by simp
      [checkG06SourcePacket499,original_g06_packet_replays_exactly_both_subtokens499,binderOk,headOk,whereOk]⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
