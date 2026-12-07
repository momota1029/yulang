import Yulang.I143WidthResume683

/-! Exact union relationships in the original masked probe semantics,
and a directional counterexample for intersection. -/
namespace Yulang.I143.C683.LatticeDefault

open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C682.CovariantChannels (E O)
open C681.Rectangles (T)

theorem record_union_step (l : Nat) (a b rest tail : T) (e : E) (ord : T → T → Prop)
    (hidden : List Nat) (o : O) :
    MaskedProbeStep rowLe e ord hidden (.record l (.union a b) (.union rest tail)) o ↔
      MaskedProbeStep rowLe e ord hidden (.union (.record l a rest) (.record l b tail)) o := by
  cases o <;> simp [MaskedProbeStep]
  all_goals split <;> simp_all <;> grind

theorem default_union_step (l : Nat) (a b f : T) (e : E) (ord : T → T → Prop)
    (hidden : List Nat) (o : O) :
    MaskedProbeStep rowLe e ord hidden (.recordDefault l (.union a b) f) o ↔
      MaskedProbeStep rowLe e ord hidden (.union (.recordDefault l a f) (.recordDefault l b f)) o := by
  cases o <;> simp [MaskedProbeStep]
  all_goals split <;> simp_all <;> grind

theorem default_inter_step (l : Nat) (a b f : T) (e : E) (ord : T → T → Prop)
    (hidden : List Nat) (o : O) :
    MaskedProbeStep rowLe e ord hidden (.inter (.recordDefault l a f) (.recordDefault l b f)) o →
      MaskedProbeStep rowLe e ord hidden (.recordDefault l (.inter a b) f) o := by
  cases o <;> simp [MaskedProbeStep]
  all_goals split <;> simp_all <;> grind

theorem record_union (l : Nat) (a b rest tail : Ty) :
    Common.Equivalent (Common.record l (.union a b) (.union rest tail))
      (.union (Common.record l a rest) (Common.record l b tail)) := by
  have h (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.record l (.union a b) (.union rest tail))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (.union (Common.record l a rest) (Common.record l b tail))) o := by
    cases d with
    | zero =>
      have em : ProbeAt rowLe r e (Common.observeTy 0 (Common.record l (.union a b) (.union rest tail))) o ↔
          ProbeAt rowLe r e (.record l (.union .bottom .bottom) (.union (Common.observeTy 0 rest) (Common.observeTy 0 tail))) o := by
        change ProbeAt rowLe r e (.record l .bottom (.union (Common.observeTy 0 rest) (Common.observeTy 0 tail))) o ↔ _
        cases r <;> cases o <;> simp [ProbeAt,CommonFinite.ProbeStep,MaskedProbeStep]
      cases r <;> exact em.trans (record_union_step l .bottom .bottom (Common.observeTy 0 rest) (Common.observeTy 0 tail) e _ [] o)
    | succ d =>
      cases r <;> exact record_union_step l (Common.observeTy d a) (Common.observeTy d b)
         (Common.observeTy (d+1) rest) (Common.observeTy (d+1) tail) e _ [] o
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mpr p),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mp p)⟩

theorem default_union (l : Nat) (a b f : Ty) :
    Common.Equivalent (Common.recordDefault l (.union a b) f)
      (.union (Common.recordDefault l a f) (Common.recordDefault l b f)) := by
  have h (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault l (.union a b) f)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (.union (Common.recordDefault l a f) (Common.recordDefault l b f))) o := by
    cases d with
    | zero =>
      have zero := record_union l .top .top a b
      exact ⟨(producerLeAt_iff_probe _ _ _).mp (zero.2 0 r) e o,
        (producerLeAt_iff_probe _ _ _).mp (zero.1 0 r) e o⟩
    | succ d =>
      cases r <;> exact default_union_step l (Common.observeTy (d+1) a) (Common.observeTy (d+1) b)
        (Common.observeTy d f) e _ [] o
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mpr p),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o p => (h d r e o).mp p)⟩

theorem intersection_not_exact (l : Nat) :
    ¬ Common.Subtype
      (.inter (Common.recordDefault l Common.exactEmpty .top)
        (Common.recordDefault l (Common.required l (.base .bool)) .top))
      (Common.recordDefault l (.inter Common.exactEmpty (Common.required l (.base .bool))) .top) := by
  intro bad
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have probe : ProbeAt rowLe 0 e
      (.recordDefault l (.inter .exactEmpty (.record l (.base .bool) .emptyRecord)) .top)
      (.field l (.base .unit)) := by simp [ProbeAt,CommonFinite.ProbeStep,MaskedProbeStep]
  have contradictionHere := (producerLeAt_iff_probe _ _ _).mp (bad 1 0) e (.field l (.base .unit)) probe
  change ProbeAt rowLe 0 e (.inter (.recordDefault l .exactEmpty .top)
    (.recordDefault l (.record l (.base .bool) .emptyRecord) .top)) (.field l (.base .unit)) at contradictionHere
  simp [ProbeAt,CommonFinite.ProbeStep,MaskedProbeStep] at contradictionHere

end Yulang.I143.C683.LatticeDefault
