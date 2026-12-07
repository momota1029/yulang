import Yulang.I143FreshArrow685

/-! The exact lower transfer uses a bottom witness and an adaptive marked
arrow, always substituting the same value for repeated occurrences. -/
namespace Yulang.I143.C685.CorrelatedTransfer
open ArrowShape (E O atStep probe_eq)
open FreshArrow (marked marked_eq markIn)
open RankOne (candidate seed atSucc candSucc)
open Common (Row Ty rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches probe_exact)
open C681.AdaptiveTags (tags tagAt next next_fresh)
open Yulang.I143.C684

private theorem trans_at (r : Nat) {A B C : T}
    (h : ProducerLeAt rowLe r A B) (w : ProducerLeAt rowLe r B C) :
    ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o p =>
    (producerLeAt_iff_probe _ _ _).mp h e o ((producerLeAt_iff_probe _ _ _).mp w e o p))

theorem marked_self (d r i : Nat) :
    let x := Common.observeTy d (marked i)
    let e : E := ⟨fun _ => x,fun _ => []⟩
    ProbeAt rowLe (r+1) e (Common.observeTy (d+1) (ConflictTag.family (seed (marked i))))
      (.arrowArgument 0) := by
  dsimp only
  rw [atSucc,CommonFinite.probeAt_union]
  change ProbeAt rowLe (r+1) _ (Common.observeTy (d+1) (marked i)) (.arrowArgument 0)
    ∧ atStep (r+1) (Common.observeTy d (marked i)) (Common.observeTy d (marked i))
  refine ⟨?_,fun _ _ z => z⟩
  rw [marked_eq (d+1) i,CommonFinite.probeAt_inter]
  apply Or.inr
  change atStep (r+1) (Common.observeTy d (marked i)) (tagAt d i)
  intro p o h
  rw [marked_eq,CommonFinite.probeAt_inter]
  exact Or.inl h

theorem packet_branch (d r : Nat) (Q : T)
    (marked_probe : ProducerLeAt rowLe (r+1) Q
      (Common.observeTy (d+1) (ConflictTag.family (seed (marked (next (tags Q))))))) :
    ∃ B ∈ branches Q, ∀ t ∈ B, ProducerLeAt rowLe r (Common.observeTy d ArrowShape.weak) t := by
  let i := next (tags Q)
  let e : E := ⟨fun _ => Common.observeTy d (marked i),fun _ => []⟩
  have step := (producerLeAt_iff_probe _ _ _).mp marked_probe e (.arrowArgument 0) (marked_self d r i)
  obtain ⟨B,has,h⟩ := (probe_exact Q r e 0).mp step
  refine ⟨B,has,fun t m => FreshArrow.forget d r i t ?_ (h t m)⟩
  exact fun j => next_fresh (tags Q) (C681.StableTagSupport.branch_support Q B has t m j)

theorem packet_transfer (d r : Nat) (Q : T)
    (bot : ProducerLeAt rowLe r Q (Common.observeTy d (ConflictTag.family (seed .bottom))))
    (fresh : ProducerLeAt rowLe r Q
      (Common.observeTy d (ConflictTag.family (seed (marked (next (tags Q))))))) :
    ProducerLeAt rowLe r Q (Common.observeTy d candidate) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    exact (producerLeAt_iff_probe _ _ _).mp bot e o
      ((CommonFinite.probeAt_union r _ _ o).mpr ⟨by rw [probe_eq]; cases o <;> trivial,h⟩)
  | succ d =>
    cases o with
    | arrowArgument k =>
      cases r with
      | zero =>
        apply (producerLeAt_iff_probe _ _ _).mp bot e _
        rw [atSucc,CommonFinite.probeAt_union]
        exact ⟨by trivial,by trivial⟩
      | succ r =>
        obtain ⟨B,m,test⟩ := packet_branch d r Q fresh
        rw [candSucc] at h
        have dom : ProducerLeAt rowLe r (e.types k) (Common.observeTy d ArrowShape.weak) :=
          (producerLeAt_iff_probe _ _ _).mpr h
        exact (probe_exact Q r e k).mpr ⟨B,m,fun t mem => trans_at r dom (test t mem)⟩
    | _ =>
      all_goals
        apply (producerLeAt_iff_probe _ _ _).mp bot e _
        rw [atSucc,CommonFinite.probeAt_union]
        rw [candSucc] at h
        refine ⟨?_,?_⟩ <;> rw [probe_eq] at h ⊢ <;> first | exact h | trivial

theorem all_ranks (d r : Nat) (Q : T) :
    ProducerLeAt rowLe r Q (Common.observeTy d candidate) ↔
      ∀ v, ProducerLeAt rowLe r Q (Common.observeTy d (ConflictTag.family v)) := by
  constructor
  · intro lower v
    exact trans_at r lower (RankOne.lower_bound v d r)
  · intro all
    exact packet_transfer d r Q (all _) (all _)

theorem packet_iff (d r : Nat) (Q : T) :
    (∀ v, ProducerLeAt rowLe r Q (Common.observeTy d (ConflictTag.family v))) ↔
    ProducerLeAt rowLe r Q (Common.observeTy d (ConflictTag.family (seed .bottom))) ∧
      ProducerLeAt rowLe r Q
        (Common.observeTy d (ConflictTag.family (seed (marked (next (tags Q)))))) := by
  refine ⟨fun h => ⟨h _,h _⟩,?_⟩
  rintro ⟨one,two⟩
  exact (all_ranks d r Q).mp (packet_transfer d r Q one two)

theorem subtype_iff (Q : Ty) :
    Common.Subtype Q candidate ↔ ∀ v, Common.Subtype Q (ConflictTag.family v) := by
  refine ⟨fun h v d r => (all_ranks d r _).mp (h d r) v,?_⟩
  intro h d r
  exact (all_ranks d r _).mpr (fun v => h v d r)

end Yulang.I143.C685.CorrelatedTransfer
