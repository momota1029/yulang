import Yulang.I143EnvelopeReindex682

/-! Product closure for modular certificates, including cases where a
record-default certificate occurs inside the product skeleton. This
theorem is not wired to the trial's executable default recognizer. -/
namespace Yulang.I143.C682.ModularEnvelope

open Common (Ty)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)

variable {ι : Type}

private theorem at_pair (d : Nat) (a b : Ty) :
    Common.observeTy (d+1) (Common.pair a b) = .pair (Common.observeTy d a) (Common.observeTy d b) := rfl

private theorem at_variant (d l : Nat) (a : Ty) :
    Common.observeTy (d+1) (Common.variant l a) = .variant l (Common.observeTy d a) := rfl

private theorem safeView (c : CovariantChannels.Channel) (Q : T) (i : Nat) (abs : i ∉ tags Q) :
    i ∉ tags (CovariantChannels.view c Q) :=
  fun h => abs (CovariantChannels.view_support c Q h)

private theorem safeDemand (c : CovariantChannels.Channel) (Q : T) (i : Nat) (abs : i ∉ tags Q)
    (xs : List T) (there : xs ∈ c.branches Q) :
    i ∉ tags (branchUnion xs) :=
  fun h => abs (union_support xs _ (CovariantChannels.supports c Q xs there) h)

def Envelope.pair (a b : Envelope ι) : Envelope ι where
  value e := Common.pair (a.value e) (b.value e)
  lower := Common.pair a.lower b.lower
  upper := Common.pair a.upper b.upper
  brackets e := ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨(a.brackets e).1,(b.brackets e).1⟩,
    (Common.common_pair_iff _ _ _ _).mpr ⟨(a.brackets e).2,(b.brackets e).2⟩⟩
  transfer := by
    intro depth r Q i abs
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [at_pair]
      constructor
      · intro h
        obtain ⟨base,left,right⟩ := (CovariantChannels.pair_target _ _ _ _).mp h
        exact (CovariantChannels.pair_target _ _ _ _).mpr ⟨base,
          (a.transfer d r _ i (safeView .first Q i abs)).1 left,
          (b.transfer d r _ i (safeView .last Q i abs)).1 right⟩
      · intro h
        obtain ⟨base,left,right⟩ := (CovariantChannels.pair_source _ _ _ _).mp h
        exact (CovariantChannels.pair_source _ _ _ _).mpr ⟨base,
          fun xs m => (a.transfer d r _ i (safeDemand .first Q i abs xs m)).2 (left xs m),
          fun xs m => (b.transfer d r _ i (safeDemand .last Q i abs xs m)).2 (right xs m)⟩

def Envelope.variant (l : Nat) (a : Envelope ι) : Envelope ι where
  value e := Common.variant l (a.value e)
  lower := Common.variant l a.lower
  upper := Common.variant l a.upper
  brackets e := ⟨(Common.common_variant_iff _ _ _).mpr (a.brackets e).1,
    (Common.common_variant_iff _ _ _).mpr (a.brackets e).2⟩
  transfer := by
    intro depth r Q i abs
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      simp only [at_variant]
      constructor
      · intro h
        obtain ⟨base,sub⟩ := (CovariantChannels.variant_target _ _ _ _).mp h
        exact (CovariantChannels.variant_target _ _ _ _).mpr ⟨base,
          (a.transfer d r _ i (safeView (.variant l) Q i abs)).1 sub⟩
      · intro h
        obtain ⟨base,sub⟩ := (CovariantChannels.variant_source _ _ _ _).mp h
        exact (CovariantChannels.variant_source _ _ _ _).mpr ⟨base,fun xs m =>
          (a.transfer d r _ i (safeDemand (.variant l) Q i abs xs m)).2 (sub xs m)⟩

end Yulang.I143.C682.ModularEnvelope
