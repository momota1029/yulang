import Yulang.I143UniversalEnvelope684

/-! Independent record observations and a certified strong arrow domain.
The argument branch existential is not exchanged with a universal. -/
namespace Yulang.I143.C684.UniversalEnvelope

open Common (Ty Row Subtype rowLe arrow)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T branches)
open C681.RankPackets (outputs branchUnion)
open C681.ArgumentProjection (branchMeet observeArrow)
open C681.AdaptiveTags (tags next next_fresh)
open C681.StableTagSupport (branch_support)
open C679.NoFiniteProbes (tagged)
open C682.ModularEnvelope (Envelope)
open Yulang.I143.C682

variable {ι : Type}
private def baseEnv : ι → Ty := fun _ => .top

def profile (m c : List Nat) (parts : Nat → Bound ι) : Bound ι where
  value ls := OptionalOnly.concrete (fun l => (parts l).value ls) m c
  lower := OptionalOnly.concrete (fun l => (parts l).lower) m c
  upper := OptionalOnly.concrete (fun l => (parts l).upper) m c
  brackets ls := ⟨OptionalOnly.concrete_mono m c (fun l _ => ((parts l).brackets ls).1),
    OptionalOnly.concrete_mono m c (fun l _ => ((parts l).brackets ls).2)⟩
  transfer d r Q := by
    cases d with
    | zero =>
      simp only [OptionalOnly.observe_zero]
      exact ⟨fun h => h baseEnv,fun h => h baseEnv⟩
    | succ d =>
      simp only [OptionalOnly.observe_succ]
      constructor
      · intro h
        have each ls := (OptionalOnly.target _ _ m c r).mp (h ls)
        exact (OptionalOnly.target _ _ m c r).mpr ⟨(each baseEnv).1,fun l opt hit =>
          ((parts l).transfer d r _).1 (fun ls => (each ls).2 l opt hit)⟩
      · intro h
        have each ls := (OptionalOnly.source _ _ m c r).mp (h ls)
        exact (OptionalOnly.source _ _ m c r).mpr ⟨(each baseEnv).1,fun l opt hit xs found =>
          ((parts l).transfer d r _).2 (fun ls => (each ls).2 l opt hit xs found)⟩

def fn (a : Envelope ι) (b : Bound ι) (ri ro : Row) : Bound ι where
  value e := arrow (a.value e) ri (b.value e) ro
  lower := arrow a.upper ri b.lower ro
  upper := arrow a.lower ri b.upper ro
  brackets e := ⟨C679.ArrowJoin.arrow_mono _ _ (a.brackets e).2 (b.brackets e).1,
    C679.ArrowJoin.arrow_mono _ _ (a.brackets e).1 (b.brackets e).2⟩
  transfer := by
    intro depth rank Q
    cases depth with
    | zero => exact ⟨fun h => h baseEnv,fun h => h baseEnv⟩
    | succ d =>
      simp only [observeArrow]
      cases rank with
      | zero =>
        constructor
        · intro h
          have each ls := (C682.NestedEnvelope.target_zero _ _ _ _ _).mp (h ls)
          exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr
            ⟨(each baseEnv).1,(b.transfer d 0 _).1 (fun ls => (each ls).2)⟩
        · intro h
          have each ls := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp (h ls)
          exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
            ⟨(each baseEnv).1,fun xs m => (b.transfer d 0 _).2 (fun ls => (each ls).2 xs m)⟩
      | succ r =>
        constructor
        · intro h
          have each ls := (C681.ResultView.target_full _ _ _ _ _ _).mp (h ls)
          let i := next (tags Q)
          have abs : i ∉ tags Q := next_fresh _
          obtain ⟨fixed,⟨xs,found,uses⟩,_⟩ := each (fun _ => tagged i)
          exact (C681.ResultView.target_full _ _ _ _ _ _).mpr
            ⟨fixed,⟨xs,found,fun t mem =>
              (a.transfer d r t i (fun j => abs (branch_support Q xs found t mem j))).2 (uses t mem)⟩,
              (b.transfer d (r+1) _).1 (fun ls => (each ls).2.2)⟩
        · intro h
          have each ls := (C681.RankPackets.source_arrow r _ _ _ _ _).mp (h ls)
          exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr
            ⟨(each baseEnv).1,
              fun xs m => ((fromTag a).transfer d r _).1 (fun ls => (each ls).2.1 xs m),
              fun xs m => (b.transfer d (r+1) _).2 (fun ls => (each ls).2.2 xs m)⟩

private theorem at_pair (d : Nat) (a b : Ty) :
    Common.observeTy (d+1) (Common.pair a b) = .pair (Common.observeTy d a) (Common.observeTy d b) := rfl

private theorem at_variant (d l : Nat) (a : Ty) :
    Common.observeTy (d+1) (Common.variant l a) = .variant l (Common.observeTy d a) := rfl

def pair (a b : Bound ι) : Bound ι where
  value e := Common.pair (a.value e) (b.value e)
  lower := Common.pair a.lower b.lower
  upper := Common.pair a.upper b.upper
  brackets e := ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨(a.brackets e).1,(b.brackets e).1⟩,
    (Common.common_pair_iff _ _ _ _).mpr ⟨(a.brackets e).2,(b.brackets e).2⟩⟩
  transfer := by
    intro d r Q
    cases d with
    | zero => exact ⟨fun h => h baseEnv,fun h => h baseEnv⟩
    | succ d =>
      simp only [at_pair]
      constructor
      · intro h
        have each ls := (CovariantChannels.pair_target _ _ _ _).mp (h ls)
        exact (CovariantChannels.pair_target _ _ _ _).mpr ⟨(each baseEnv).1,
          (a.transfer d r _).1 (fun ls => (each ls).2.1),
          (b.transfer d r _).1 (fun ls => (each ls).2.2)⟩
      · intro h
        have each ls := (CovariantChannels.pair_source _ _ _ _).mp (h ls)
        exact (CovariantChannels.pair_source _ _ _ _).mpr ⟨(each baseEnv).1,
          fun xs m => (a.transfer d r _).2 (fun ls => (each ls).2.1 xs m),
          fun xs m => (b.transfer d r _).2 (fun ls => (each ls).2.2 xs m)⟩

def variant (l : Nat) (a : Bound ι) : Bound ι where
  value e := Common.variant l (a.value e)
  lower := Common.variant l a.lower
  upper := Common.variant l a.upper
  brackets e := ⟨(Common.common_variant_iff _ _ _).mpr (a.brackets e).1,
    (Common.common_variant_iff _ _ _).mpr (a.brackets e).2⟩
  transfer := by
    intro d r Q
    cases d with
    | zero => exact ⟨fun h => h baseEnv,fun h => h baseEnv⟩
    | succ d =>
      simp only [at_variant]
      constructor
      · intro h
        have each ls := (CovariantChannels.variant_target _ _ _ _).mp (h ls)
        exact (CovariantChannels.variant_target _ _ _ _).mpr
          ⟨(each baseEnv).1,(a.transfer d r _).1 (fun ls => (each ls).2)⟩
      · intro h
        have each ls := (CovariantChannels.variant_source _ _ _ _).mp (h ls)
        exact (CovariantChannels.variant_source _ _ _ _).mpr
          ⟨(each baseEnv).1,fun xs m => (a.transfer d r _).2 (fun ls => (each ls).2 xs m)⟩

end Yulang.I143.C684.UniversalEnvelope
