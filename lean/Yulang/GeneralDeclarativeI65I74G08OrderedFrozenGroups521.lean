import Yulang.GeneralDeclarativeI65I74G08AttachedFrozenPacket521

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)

inductive OrderedFrozenGroups521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis : Nat) :
    Nat → List FrozenGroupReport521 → Type where
  | nil {i} : OrderedFrozenGroups521 s f vis i []
  | cons {i here rest} : G08GroupAtFrame521 s f vis i here → OrderedFrozenGroups521 s f vis (i+1) rest →
      OrderedFrozenGroups521 s f vis i (here::rest)

def readOrderedFrozenGroups521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis : Nat) :
    (i : Nat) → (packets : List FrozenGroupWire521) →
      Option (OrderedFrozenGroups521 s f vis i (packets.map Prod.fst))
  | _,[] => some .nil
  | i,(r,w)::rest => do
    let here ← readFrozenGroupAtFrame521 s f vis i r w
    let tail ← readOrderedFrozenGroups521 s f vis (i+1) rest
    some (.cons here tail)

theorem independently_attached_groups_admit_finite_packets_in_their_complete_written_argument_order521
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis i reports}
    (t : OrderedFrozenGroups521 s f vis i reports) :
    ∃ packets : List FrozenGroupWire521, packets.map Prod.fst = reports ∧
      (readOrderedFrozenGroups521 s f vis i packets).isSome = true := by
  induction t with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons i r rs here rest ih =>
    obtain ⟨w,read⟩ := every_independent_frozen_group_attachment_has_an_exact_finite_read_at_the_same_frame521 here
    obtain ⟨packets,source,got⟩ := ih
    obtain ⟨list,tail⟩ := Option.isSome_iff_exists.mp got
    exact ⟨(r,w)::packets,by simp [source],by simp [readOrderedFrozenGroups521,read,tail]⟩

theorem every_independently_read_argument_from_the_mixed_group_tape_has_original_meaning_in_an_old_fit521
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis i reports}
    (t : OrderedFrozenGroups521 s f vis i reports) (m : I72.Model) (fit : Fits p.old.state m)
    (j : Nat) {r : FrozenGroupReport521} (scope : reports[j]? = some r) :
    ∃ a : G08GroupAtFrame521 s f vis (i+j) r, GroupAtFrameMeaning521 a m := by
  induction t generalizing j with
  | nil => simp at scope
  | @cons i actual rs packet rest ih =>
    cases j with
    | zero =>
      have same : actual = r := by simpa using scope
      subst r
      exact ⟨packet,both_frozen_attached_group_lanes_retain_their_original_meaning_in_every_old_model521 packet m fit⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact ih j (by simpa using scope)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
