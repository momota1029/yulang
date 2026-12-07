import Yulang.I143WidthUnionView683

/-! Closed absence is not open absence. A one-sided label opposite an exact-empty
record can yield optional probes that no ordinary flat required layout realizes. -/
namespace Yulang.I143.C683.ClosedOverlapBarrier

open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C682.CovariantChannels (E O)

def env : E := ⟨fun _ => .top,fun _ => []⟩
def yes (l : Nat) : O := .optional l (.base .bool)
def no (l : Nat) : O := .optional l (.base .unit)
def required (l : Nat) : Ty := Common.record l (.base .bool) Common.emptyRecord
def joined (l : Nat) : Ty := .union (required l) Common.exactEmpty
def met (l : Nat) : Ty := .inter (required l) Common.exactEmpty

private theorem agreement {a b : Ty} (h : Common.Equivalent a b) (o : O) :
    ProbeAt rowLe 0 env (Common.observeTy 1 a) o ↔ ProbeAt rowLe 0 env (Common.observeTy 1 b) o :=
  ⟨(producerLeAt_iff_probe _ _ _).mp (h.2 1 0) env o,
    (producerLeAt_iff_probe _ _ _).mp (h.1 1 0) env o⟩

private theorem union_optional_yes (l : Nat) :
    ProbeAt rowLe 0 env (Common.observeTy 1 (joined l)) (yes l) := by
  change ProbeAt rowLe 0 env (.union (.record l (.base .bool) .emptyRecord) .exactEmpty) (.optional l (.base .bool))
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem union_optional_no (l : Nat) :
    ¬ ProbeAt rowLe 0 env (Common.observeTy 1 (joined l)) (no l) := by
  change ¬ ProbeAt rowLe 0 env (.union (.record l (.base .bool) .emptyRecord) .exactEmpty) (.optional l (.base .unit))
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem union_no_required (l : Nat) :
    ¬ ProbeAt rowLe 0 env (Common.observeTy 1 (joined l)) (.field l .trivial) := by
  change ¬ ProbeAt rowLe 0 env (.union (.record l (.base .bool) .emptyRecord) .exactEmpty) (.field l .trivial)
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

theorem union_no_flat (l : Nat) (closed : Bool) (ls : List Nat) (p : Nat → Ty) :
    ¬ Common.Equivalent (joined l) (WidthTable.concrete closed p ls) := by
  intro h
  by_cases mem : l ∈ ls
  · apply union_no_required l
    apply (agreement h _).mpr
    rw [WidthTable.observe_succ,WidthTable.field]
    exact ⟨mem,CommonFinite.probeAt_trivial _ _⟩
  · have a := (agreement h _).mp (union_optional_yes l)
    have b := union_optional_no l
    apply b
    apply (agreement h _).mpr
    simp only [WidthTable.observe_succ,yes,WidthTable.optional,mem,false_and,false_or,
      not_false_eq_true,and_true] at a
    simp only [WidthTable.observe_succ,no,WidthTable.optional,mem,false_and,false_or,
      not_false_eq_true,and_true]
    exact Or.inl (a.elim id (fun h => by cases h))

private theorem inter_required (l : Nat) :
    ProbeAt rowLe 0 env (Common.observeTy 1 (met l)) (.field l .trivial) := by
  change ProbeAt rowLe 0 env (.inter (.record l (.base .bool) .emptyRecord) .exactEmpty) (.field l .trivial)
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem inter_optional_unit (l : Nat) :
    ProbeAt rowLe 0 env (Common.observeTy 1 (met l)) (no l) := by
  change ProbeAt rowLe 0 env (.inter (.record l (.base .bool) .emptyRecord) .exactEmpty) (.optional l (.base .unit))
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem inter_no_required_unit (l : Nat) :
    ¬ ProbeAt rowLe 0 env (Common.observeTy 1 (met l)) (.field l (.base .unit)) := by
  change ¬ ProbeAt rowLe 0 env (.inter (.record l (.base .bool) .emptyRecord) .exactEmpty) (.field l (.base .unit))
  simp [ProbeAt,ProbeStep,MaskedProbeStep]

theorem inter_no_flat (l : Nat) (closed : Bool) (ls : List Nat) (p : Nat → Ty) :
    ¬ Common.Equivalent (met l) (WidthTable.concrete closed p ls) := by
  intro h
  have member := (agreement h _).mp (inter_required l)
  rw [WidthTable.observe_succ,WidthTable.field] at member
  have optional := (agreement h _).mp (inter_optional_unit l)
  simp only [WidthTable.observe_succ,no,WidthTable.optional,member.1,true_and,not_true_eq_false,
    and_false,false_or] at optional
  apply inter_no_required_unit l
  apply (agreement h _).mpr
  rw [WidthTable.observe_succ,WidthTable.field]
  exact ⟨member.1,optional.elim id (fun h => by cases h)⟩

end Yulang.I143.C683.ClosedOverlapBarrier
