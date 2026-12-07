import Yulang.I143DualEnvelope684

/-! There are coherent profiles that cannot share a payload map. -/
namespace Yulang.I143.C684.DualBarrier
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C682.CovariantChannels (E O)

def payload (opt : Bool) (_ : Nat) : Ty :=
  if opt then .inter (.base .bool) (.base .unit) else .base .bool

def sample (l : Nat) : Ty := DualChannels.concrete payload [l] [l]

def env : E := ⟨fun _ => .top,fun _ => []⟩

theorem coherent (l : Nat) : DualChannels.Coherent payload [l] [l] := by
  intro k _ _
  exact ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1

private theorem same_probes {a b : Ty} (h : Common.Equivalent a b) (o : O) :
    ProbeAt rowLe 0 env (Common.observeTy 1 a) o ↔ ProbeAt rowLe 0 env (Common.observeTy 1 b) o :=
  ⟨(producerLeAt_iff_probe _ _ _).mp (h.2 1 0) env o,
    (producerLeAt_iff_probe _ _ _).mp (h.1 1 0) env o⟩

def sees (opt : Bool) (l : Nat) (o : O) : Prop :=
  ProbeAt rowLe 0 env (Common.observeTy 1 (sample l)) (C682.FieldChannels.wrap opt l o)

theorem channel (opt : Bool) (l : Nat) (o : O) :
    sees opt l o ↔ ProbeAt rowLe 0 env (Common.observeTy 0 (payload opt l)) o := by
  unfold sees sample
  rw [DualChannels.observe_succ]
  exact DualChannels.channel _ _ _ _ _ (DualChannels.fit_observed 0 0 _ _ _ (coherent l)) _ _ _
    (by cases opt <;> simp [SplitChannels.Tracks])

theorem no_tied_representation (l : Nat) (p : Nat → Ty) (m c : List Nat) :
    ¬ Common.Equivalent (sample l) (OptionalOnly.concrete p m c) := by
  intro h
  let p' := fun j => Common.observeTy 0 (p j)
  have compare (opt : Bool) (o : O) :
      sees opt l o ↔ ProbeAt rowLe 0 env (OptionalOnly.surface p' m c) (C682.FieldChannels.wrap opt l o) := by
    unfold sees
    rw [← OptionalOnly.observe_succ]
    exact same_probes h _
  have visible : sees false l .trivial := (channel false l _).mpr (CommonFinite.probeAt_trivial _ _)
  have mIn : l ∈ m := ((OptionalOnly.field_mask p' m c l 0 env [] .trivial).mp
    ((compare false _).mp visible)).1.1
  have yes : sees true l (.base .unit) := (channel true l _).mpr (by
    change ProbeAt rowLe 0 env (.inter (.base .bool) (.base .unit)) (.base .unit)
    simp [ProbeAt,ProbeStep,MaskedProbeStep])
  have no : ¬ sees false l (.base .unit) := fun hc => by
    have k := (channel false l _).mp hc
    change ProbeAt rowLe 0 env (.base .bool) (.base .unit) at k
    simp [ProbeAt,ProbeStep,MaskedProbeStep] at k
  by_cases hc : l ∈ c
  · have ph := (OptionalOnly.channel p' m c l 0 env true (.base .unit) hc).mp ((compare true _).mp yes)
    exact no ((compare false _).mpr ((OptionalOnly.channel p' m c l 0 env false (.base .unit) mIn).mpr ph))
  · have claim : sees true l (.base .int) := (compare true _).mpr
      ((OptionalOnly.optional_mask p' m c l 0 env [] (.base .int)).mpr
        (Or.inr (Or.inl ⟨rfl,hc,List.not_mem_nil⟩)))
    have k := (channel true l _).mp claim
    change ProbeAt rowLe 0 env (.inter (.base .bool) (.base .unit)) (.base .int) at k
    simp [ProbeAt,ProbeStep,MaskedProbeStep] at k

end Yulang.I143.C684.DualBarrier
