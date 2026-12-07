import Yulang.I143StructuredResume685

namespace Yulang.I143.C685.Unattained
open Common (Ty Row rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E atStep probe_eq)
open C681.Rectangles (T)
open Yulang.I143.C684

private theorem stable_output (t : Ty) (e e' : E) (a b : T → T → Prop)
    (d d' : Nat) (s s' : CommonSyntax.State Row → T) (h h' : List Nat) (ro : Row) :
    MaskedProbeStep rowLe e a h (t.evalAt d s) (.arrowOutputRow ro) →
      MaskedProbeStep rowLe e' b h' (t.evalAt d' s') (.arrowOutputRow ro) := by
  induction t generalizing h h' <;> simp_all [CommonSyntax.Layer.evalAt,MaskedProbeStep]
  case union l r il ir => exact fun a b => ⟨il h h' a,ir h h' b⟩
  case mask more q iq => exact iq (h ++ more) (h' ++ more)
  case inter l r il ir =>
    exact fun p => p.elim (fun m => Or.inl (il h h' m)) (fun m => Or.inr (ir h h' m))
  case recordDefault => cases d <;> cases d' <;> simp [MaskedProbeStep]

theorem stable_observation (t : Ty) (e e' : E) (d d' r r' : Nat) (ro : Row)
    (seen : ProbeAt rowLe r e (Common.observeTy d t) (.arrowOutputRow ro)) :
    ProbeAt rowLe r' e' (Common.observeTy d' t) (.arrowOutputRow ro) := by
  rw [probe_eq] at seen ⊢
  exact stable_output t e e' _ _ d d' _ _ [] [] ro seen

theorem not_attained_at (d r : Nat) (v : Fin 2 → Ty) :
    ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (ConflictTag.family v))
      (Common.observeTy (d+1) RankOne.candidate) := by
  intro cmp
  let W := Common.observeTy d ArrowShape.weak
  let e : E := ⟨fun _ => W,fun _ => []⟩
  have output : ProbeAt rowLe (r+1) e (Common.observeTy (d+1) RankOne.candidate)
      (.arrowOutputRow rowEmpty) := Common.rowLe_refl _
  have arg : ProbeAt rowLe (r+1) e (Common.observeTy (d+1) RankOne.candidate)
      (.arrowArgument 0) := fun _ _ h => h
  have xOut := (producerLeAt_iff_probe _ _ _).mp cmp e _ output
  rw [RankOne.atSucc,CommonFinite.probeAt_union] at xOut
  have xArg := (producerLeAt_iff_probe _ _ _).mp cmp e _ arg
  rw [RankOne.atSucc,CommonFinite.probeAt_union] at xArg
  have passes := stable_observation (v 0) e e (d+1) d (r+1) r rowEmpty xOut.1
  have absent : ProbeAt rowLe r e W (.arrowOutputRow rowEmpty) := xArg.2 e _ passes
  change ProbeAt rowLe r e (Common.observeTy d ArrowShape.weak) (.arrowOutputRow rowEmpty) at absent
  rw [FreshArrow.weak_eq,probe_eq] at absent
  exact absent (0,[]) trivial

theorem no_single_assignment (d r : Nat) (v : Fin 2 → Ty) :
    ¬ (∀ Q, ProducerLeAt rowLe (r+1) Q (Common.observeTy (d+1) (ConflictTag.family v)) →
      ProducerLeAt rowLe (r+1) Q (Common.observeTy (d+1) RankOne.candidate)) := by
  intro one
  exact not_attained_at d r v (one _ ((producerLeAt_iff_probe _ _ _).mpr (fun _ _ h => h)))

theorem zero_rank_bottom (d : Nat) (Q : T) :
    ProducerLeAt rowLe 0 Q (Common.observeTy d (ConflictTag.family (RankOne.seed .bottom))) ↔
      ProducerLeAt rowLe 0 Q (Common.observeTy d RankOne.candidate) := by
  constructor
  · intro convert
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    apply (producerLeAt_iff_probe _ _ _).mp convert e o
    cases d with
    | zero =>
      exact (CommonFinite.probeAt_union _ _ _ _).mpr
        ⟨CommonFinite.probeAt_bottom _ _,h⟩
    | succ d =>
      rw [RankOne.atSucc,CommonFinite.probeAt_union]
      refine ⟨CommonFinite.probeAt_bottom _ _,?_⟩
      rw [RankOne.candSucc] at h
      cases o <;> exact h
  · intro verify
    exact (CorrelatedTransfer.all_ranks d 0 Q).mp verify _

theorem no_closed_cover {ι : Type} (branches : ι → Core.PresenceGeneration.TyTerm _root_.Empty) :
    ¬ ∀ Q : Ty, (∀ v, Common.Subtype Q (ConflictTag.family v)) ↔
      ∃ i, Common.Subtype Q ((branches i).eval Common.model _root_.Empty.elim) := by
  intro exactCover
  obtain ⟨i,low⟩ := (exactCover RankOne.candidate).mp (fun v => RankOne.lower_bound v)
  let bound := (branches i).eval Common.model _root_.Empty.elim
  have result := (exactCover bound).mpr ⟨i,Common.subtype_refl _⟩
  exact TermBoundary.no_closed_term (branches i) ⟨(CorrelatedTransfer.subtype_iff bound).mpr result,low⟩

end Yulang.I143.C685.Unattained
