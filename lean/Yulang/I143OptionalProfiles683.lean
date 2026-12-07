import Yulang.I143DefaultUnionRepair683

/-! The first non-flat shape has two distinct channels. Compute both against
arbitrary payloads, observation ranks, and contextual environments. -/
namespace Yulang.I143.C683.OptionalProfiles

open Common (rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep MaskedProbeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)

def one (l : Nat) (p : T) : T := .record l p .emptyRecord

theorem union_field (l r : Nat) (p : T) (e : E) (hidden : List Nat) (o : O) :
    ¬ MaskedProbeAt rowLe r e hidden (.union (one l p) .exactEmpty) (.field l o) := by
  cases r <;> simp [MaskedProbeAt,MaskedProbeStep]

theorem union_optional (l r : Nat) (p : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.union (one l p) .exactEmpty) (.optional l o) ↔
      if l ∈ hidden then o = .trivial else ProbeAt rowLe r e p o := by
  by_cases h : l ∈ hidden <;> cases r <;>
    simp [one,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,h]

theorem inter_field (l r : Nat) (p : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.inter (one l p) .exactEmpty) (.field l o) ↔
      l ∉ hidden ∧ ProbeAt rowLe r e p o := by
  by_cases h : l ∈ hidden <;> cases r <;>
    simp [one,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,h]

theorem inter_optional (l r : Nat) (p : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.inter (one l p) .exactEmpty) (.optional l o) ↔
      l ∉ hidden ∨ o = .trivial := by
  by_cases h : l ∈ hidden <;> cases r <;>
    simp [one,MaskedProbeAt,MaskedProbeStep,h]

end Yulang.I143.C683.OptionalProfiles
