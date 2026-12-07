import Yulang.I143ModularEnvelope682

/-! An exact head payload comparison over an arbitrary invariant tail,
then the closed-default specialization. -/
namespace Yulang.I143.C682.FixedTail

open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open CovariantChannels (E O)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)
open FieldChannels (wrap parts view demand view_probe view_exact demand_exact)

theorem head_own (l : Nat) (x tail : T) (r : Nat) (e : E) (opt : Bool) (o : O) :
    ProbeAt rowLe r e (.record l x tail) (wrap opt l o) ↔ ProbeAt rowLe r e x o := by
  cases r <;> cases opt <;> simp [wrap,ProbeAt,ProbeStep,MaskedProbeStep]

private theorem away (l : Nat) (a b tail : T) (r : Nat) (e : E) (o : O)
    (off : ∀ opt p, o ≠ wrap opt l p) :
    ProbeAt rowLe r e (.record l a tail) o ↔
      ProbeAt rowLe r e (.record l b tail) o := by
  cases o <;> try (cases r <;> rfl)
  case field k p =>
    have neq : k ≠ l := fun h => off false p (by subst k; rfl)
    cases r <;> simp [ProbeAt,ProbeStep,MaskedProbeStep,neq]
  case optional k p =>
    have neq : k ≠ l := fun h => off true p (by subst k; rfl)
    cases r <;> simp [ProbeAt,ProbeStep,MaskedProbeStep,neq]

private theorem classify (l : Nat) (o : O) :
    (∃ opt p, o = wrap opt l p) ∨ (∀ opt p, o ≠ wrap opt l p) :=
  Classical.em _ |>.elim Or.inl (fun hn => Or.inr (fun opt p h => hn ⟨opt,p,h⟩))

private theorem top_only (r : Nat) (e : E) (o : O) (p : ProbeAt rowLe r e .top o) :
    o = .trivial := by cases r <;> cases o <;> first | rfl | contradiction

theorem target (Q A tail : T) (l r : Nat) :
    ProducerLeAt rowLe r Q (.record l A tail) ↔
      ProducerLeAt rowLe r Q (.record l .top tail) ∧
      ∀ opt, ProducerLeAt rowLe r (view l Q opt) A := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have both (opt : Bool) : parts l Q [] opt ≠ [] ∧ ProducerLeAt rowLe r (view l Q opt) A :=
      (view_exact l Q A r opt).mp (fun e o a => probe e (wrap opt l o) ((head_own _ _ _ _ _ _ _).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun opt => (both opt).2⟩
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · have only := top_only r e p ((head_own _ _ _ _ _ _ _).mp seen)
      subst p
      exact (view_exact l Q A r opt).mpr (both opt) e .trivial (CommonFinite.probeAt_trivial _ _)
    · exact probe e o ((away _ _ _ _ _ _ _ awayCase).mp seen)
  · rintro ⟨base,h⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (opt : Bool) : parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((view_probe l Q r e opt .trivial).mp
        (probe e (wrap opt l .trivial) ((head_own _ _ _ _ _ _ _).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (view_exact l Q A r opt).mpr ⟨gate opt,h opt⟩ e p ((head_own _ _ _ _ _ _ _).mp seen)
    · exact probe e o ((away _ _ _ _ _ _ _ awayCase).mp seen)

theorem source (Q A tail : T) (l r : Nat) :
    ProducerLeAt rowLe r (.record l A tail) Q ↔
      ProducerLeAt rowLe r (.record l .bottom tail) Q ∧
      ∀ opt, demand l Q A r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun opt =>
      (demand_exact l Q A r opt).mp (fun e p seen => (head_own _ _ _ _ _ _ _).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (head_own _ _ _ _ _ _ _).mpr (CommonFinite.probeAt_bottom _ _)
    · exact (away _ _ _ _ _ _ _ awayCase).mp (probe e o seen)
  · rintro ⟨base,h⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify l o with ⟨opt,p,rfl⟩ | awayCase
    · exact (head_own _ _ _ _ _ _ _).mpr ((demand_exact l Q A r opt).mpr (h opt) e p seen)
    · exact (away _ _ _ _ _ _ _ awayCase).mp (probe e o seen)

theorem finite_closed (l r : Nat) (fallback : T) (e : E) (hidden : List Nat) (o : O) :
    MaskedProbeAt rowLe r e hidden (.recordDefault l .exactEmpty fallback) o ↔
      MaskedProbeAt rowLe r e hidden (.record l fallback .exactEmpty) o := by
  cases o <;> try (cases r <;> rfl)
  case field n sub =>
    by_cases active : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,present⟩ := active
      cases r <;> simp [MaskedProbeAt,MaskedProbeStep,present]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,active]
  case optional n sub =>
    by_cases active : n = l ∧ l ∉ hidden
    · obtain ⟨rfl,present⟩ := active
      cases r <;> cases sub <;> simp [MaskedProbeAt,MaskedProbeStep,present]
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,active]

theorem probes_closed (l r : Nat) (fallback : T) (e : E) (o : O) :
    ProbeAt rowLe r e (.recordDefault l .exactEmpty fallback) o ↔
      ProbeAt rowLe r e (.record l fallback .exactEmpty) o := by
  have h := finite_closed l r fallback e [] o
  cases r <;> exact h

theorem concrete_closed (l : Nat) (fallback : Ty) :
    Common.Equivalent (Common.recordDefault l Common.exactEmpty fallback)
      (Common.record l fallback Common.exactEmpty) := by
  constructor <;> intro d r <;> apply (producerLeAt_iff_probe _ _ _).mpr <;> intro e o h
  · cases d with
    | zero => exact h
    | succ d => exact (probes_closed l r (Common.observeTy d fallback) e o).mpr h
  · cases d with
    | zero => exact h
    | succ d => exact (probes_closed l r (Common.observeTy d fallback) e o).mp h

end Yulang.I143.C682.FixedTail

namespace Yulang.I143.C682.ModularEnvelope

open Common (Ty Row rowLe Subtype)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)
open C679.NoFiniteProbes (tagged)

private theorem closed_mono (l : Nat) {a b : Ty} (le : Subtype a b) :
    Subtype (Common.recordDefault l Common.exactEmpty a) (Common.recordDefault l Common.exactEmpty b) :=
  Common.subtype_trans (FixedTail.concrete_closed l a).1
    (Common.subtype_trans (Common.common_record_mono l le (Common.subtype_refl _))
      (FixedTail.concrete_closed l b).2)

/-- At exact-empty the fallback matters. This is a separate kernel
envelope rule, not a published inference continuation. -/
def Envelope.defaultClosed {ι : Type} (b : Envelope ι) (l : Nat) : Envelope ι where
  value e := Common.recordDefault l Common.exactEmpty (b.value e)
  lower := Common.recordDefault l Common.exactEmpty b.lower
  upper := Common.recordDefault l Common.exactEmpty b.upper
  brackets e := ⟨closed_mono l (b.brackets e).1,closed_mono l (b.brackets e).2⟩
  transfer := by
    intro depth r Q i fresh
    cases depth with
    | zero => exact ⟨id,id⟩
    | succ d =>
      let e : ι → Ty := fun _ => tagged i
      constructor
      · intro h
        have old : ProducerLeAt rowLe r Q (.record l (Common.observeTy d (b.value e)) .exactEmpty) :=
          (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
            (producerLeAt_iff_probe _ _ _).mp h en o ((FixedTail.probes_closed l r _ en o).mpr m))
        obtain ⟨base,child⟩ := (FixedTail.target _ _ _ _ _).mp old
        have now : ProducerLeAt rowLe r Q (.record l (Common.observeTy d b.lower) .exactEmpty) :=
          (FixedTail.target _ _ _ _ _).mpr ⟨base,fun opt =>
            (b.transfer d r _ i (fun m => fresh (FieldChannels.view_support l Q opt m))).1 (child opt)⟩
        exact (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
          (producerLeAt_iff_probe _ _ _).mp now en o ((FixedTail.probes_closed l r _ en o).mp m))
      · intro h
        have old : ProducerLeAt rowLe r (.record l (Common.observeTy d (b.value e)) .exactEmpty) Q :=
          (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
            (FixedTail.probes_closed l r _ en o).mp ((producerLeAt_iff_probe _ _ _).mp h en o m))
        obtain ⟨base,child⟩ := (FixedTail.source _ _ _ _ _).mp old
        have now : ProducerLeAt rowLe r (.record l (Common.observeTy d b.upper) .exactEmpty) Q :=
          (FixedTail.source _ _ _ _ _).mpr ⟨base,fun opt xs there =>
            (b.transfer d r _ i (fun m =>
              fresh (union_support xs _ (FieldChannels.supports l Q [] opt xs there) m))).2 (child opt xs there)⟩
        exact (producerLeAt_iff_probe _ _ _).mpr (fun en o m =>
          (FixedTail.probes_closed l r _ en o).mpr ((producerLeAt_iff_probe _ _ _).mp now en o m))

end Yulang.I143.C682.ModularEnvelope
