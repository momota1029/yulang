import Yulang.I143FlatRecord682

/-! A narrow, exact default normalization for one known *other* field
on an open width tail. It deliberately does not claim the same law for
an exact-empty tail, arbitrary field source, or same-label default. -/
namespace Yulang.I143.C682.FlatDefault

open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open CovariantChannels (E O)
open C681.Rectangles (T)

theorem finite_width (l k r : Nat) (different : l ≠ k) (x fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l (.record k x .emptyRecord) fallback) o ↔
      MaskedProbeAt rowLe r e hidden (.record l .top (.record k x .emptyRecord)) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases active : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,present⟩ := active
      cases r <;> cases sub <;> simp [MaskedProbeAt,MaskedProbeStep,present,different]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,active]
  case optional n sub =>
    by_cases active : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,present⟩ := active
      cases r <;> cases sub <;> simp [MaskedProbeAt,MaskedProbeStep,present,different]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,active]

theorem finite_probes (l k r : Nat) (different : l ≠ k) (x fallback : T) (e : E) (o : O) :
    ProbeAt rowLe r e (.recordDefault l (.record k x .emptyRecord) fallback) o ↔
      ProbeAt rowLe r e (.record l .top (.record k x .emptyRecord)) o := by
  have h := finite_width l k r different x fallback e [] o
  cases r <;> exact h

def original (l k : Nat) (x fallback : Ty) : Ty :=
  Common.recordDefault l (Common.required k x) fallback

def comparison (l k : Nat) (x : Ty) : Ty :=
  Common.record l .top (Common.required k x)

theorem positive_depth (l k d r : Nat) (different : l ≠ k) (x fallback : Ty) (e : E) (o : O) :
    ProbeAt rowLe r e (Common.observeTy (d+1) (original l k x fallback)) o ↔
      ProbeAt rowLe r e (Common.observeTy (d+1) (comparison l k x)) o :=
  finite_probes l k r different (Common.observeTy d x) (Common.observeTy d fallback) e o

theorem concrete_width (l k : Nat) (different : l ≠ k) (x fallback : Ty) :
    Common.Equivalent (original l k x fallback) (comparison l k x) := by
  constructor <;> intro d r <;> apply (producerLeAt_iff_probe _ _ _).mpr <;> intro e o h
  · cases d with
    | zero => exact h
    | succ d => exact (positive_depth l k d r different x fallback e o).mpr h
  · cases d with
    | zero => exact h
    | succ d => exact (positive_depth l k d r different x fallback e o).mp h

theorem fallback_irrelevant (l k : Nat) (different : l ≠ k) (x a b : Ty) :
    Common.Equivalent (original l k x a) (original l k x b) :=
  ⟨Common.subtype_trans (concrete_width l k different x a).1 (concrete_width l k different x b).2,
    Common.subtype_trans (concrete_width l k different x b).1 (concrete_width l k different x a).2⟩

end Yulang.I143.C682.FlatDefault
