import Yulang.I143EnvelopeResume681

/-! When the arrow result itself shares the binder, a fresh result
probe uses one branch of result demands. That branch then accepts
all result probes, so bottom is safe in the concrete envelope. -/
namespace Yulang.I143.C681.FullySharedEnvelope

open Common (Ty Row Subtype arrow rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open Rectangles (T branches)
open RankPackets (outputs out_exact target_arrow)
open StableTagSupport (branch_support)
open UnboundedBundles (output_support)
open AdaptiveTags (tags next next_fresh)
open FreshBit (atom)
open FreshUniversal (everyProbe root_fresh)
open ConcreteEnvelope (envelopeDomain inner_replace)
open ArgumentProjection (branchMeet guards outer_exact observeArrow)
open Yulang.I143.C679.NoFiniteProbes (tagged varying edge inner)
open Yulang.I143.C679

private abbrev empty := Common.rowEmpty

theorem result_fresh_absorbs (Q : T) (rank j : Nat) (e : CommonFinite.Environment Row)
    (fresh : j ∉ tags Q) (vis : ProbeAt rowLe rank e Q (.arrowResult (.variant j .trivial))) :
    ∀ e' o, ProbeAt rowLe rank e' Q (.arrowResult o) := by
  obtain ⟨C,inQ,fetch⟩ := (out_exact Q rank e _).mp vis
  have all (D : T) (m : D ∈ C) : everyProbe D := by
    have abs : j ∉ tags D := fun bad => fresh (output_support Q C inQ D m bad)
    have seen := fetch D m
    cases rank <;> exact root_fresh D j abs e _ [] seen
  intro ctx o
  apply (out_exact Q rank ctx o).mpr
  refine ⟨C,inQ,?_⟩
  intro D m
  cases rank <;> exact all D m ctx _ [] o

theorem strengthen_result (Q A R : T) (ri ro : Row) (rank j : Nat) (rich : Bool)
    (fresh : j ∉ tags Q) (all : ProducerLeAt rowLe rank Q (.arrow A ri (atom rich j) ro)) :
    ProducerLeAt rowLe rank Q (.arrow A ri R ro) := by
  apply (producerLeAt_iff_probe rank _ _).mpr
  intro ctx o seen
  cases o
  case arrowResult p =>
    have probe : ProbeAt rowLe rank ctx (.arrow A ri (atom rich j) ro)
        (.arrowResult (.variant j .trivial)) := by
      cases rank <;> cases rich <;> exact ⟨rfl,True.intro⟩
    have has := (producerLeAt_iff_probe rank _ _).mp all ctx (.arrowResult (.variant j .trivial)) probe
    exact result_fresh_absorbs Q rank j ctx fresh has ctx p
  all_goals
    apply (producerLeAt_iff_probe rank _ _).mp all ctx _
    cases rank <;> exact seen

theorem domain_replace (Q L R result : T) (rank j : Nat) (innerRich outerRich : Bool)
    (fresh : j ∉ tags Q)
    (all : ProducerLeAt rowLe rank Q (.arrow (FreshUniversal.self (atom innerRich j)) empty (atom outerRich j) empty)) :
    ProducerLeAt rowLe rank Q (.arrow (.arrow L empty R empty) empty result empty) := by
  cases rank with
  | zero =>
    have same := (RankBoundary.zero_ignores_input Q _ (.arrow L empty R empty) (atom outerRich j) _ _).mp all
    exact strengthen_result _ _ _ _ _ 0 j outerRich fresh same
  | succ rank =>
    obtain ⟨fixed,C,m,held⟩ := (target_arrow rank Q _ _ _ _).mp all
    apply (target_arrow rank Q _ _ _ _).mpr
    refine ⟨strengthen_result _ _ _ _ _ (rank+1) j outerRich fresh fixed,C,m,?_⟩
    intro D dm
    exact inner_replace D L R rank j innerRich
      (fun jD => fresh (branch_support Q C m D dm jD)) (held D dm)

theorem observe_shared (depth j : Nat) :
    Common.observeTy (depth+2) (varying (tagged j)) =
      .arrow (FreshUniversal.self (atom (depth != 0) j)) empty (atom true j) empty := by
  unfold varying inner edge FreshUniversal.self
  have step : depth+2 = (depth+1)+1 := by omega
  rw [step,observeArrow,observeArrow,CandidateCheck.chosen_tag,CandidateCheck.chosen_tag]
  rfl

theorem lower (a : Ty) : Subtype envelopeDomain (varying a) :=
  ArrowJoin.arrow_mono _ _
    (ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.bottom_subtype _)
      (CommonEffectTypeNormalisation.subtype_top _))
    (CommonEffectTypeNormalisation.bottom_subtype _)

theorem least (U R : Ty) (ri ro : Row) :
    (∀ a, Subtype (arrow (varying a) ri R ro) U) ↔
      Subtype (arrow envelopeDomain ri R ro) U := by
  constructor
  · intro all
    apply (outer_exact U envelopeDomain R ri ro).mpr
    refine ⟨((outer_exact U (varying .top) R ri ro).mp (all .top)).1,?_⟩
    intro d r C found
    let Q := branchMeet C
    let j := next (tags Q)
    have someTag := ((outer_exact U (varying (tagged j)) R ri ro).mp (all (tagged j))).2 d r C found
    cases d with
    | zero => exact someTag
    | succ d =>
      cases d with
      | zero =>
        have old : Common.observeTy (0+1) (varying (tagged j)) =
            .arrow (.arrow .bottom empty .bottom empty) empty (atom false j) empty := by rfl
        have envelope : Common.observeTy 1 envelopeDomain =
            .arrow (.arrow .bottom empty .bottom empty) empty .bottom empty := by rfl
        rw [old] at someTag
        rw [envelope]
        exact strengthen_result _ _ _ _ _ r j false (next_fresh _) someTag
      | succ d =>
        rw [observe_shared] at someTag
        rw [ConcreteEnvelope.envelope_deep]
        exact domain_replace Q .bottom .top .bottom r j (d != 0) true (next_fresh _) someTag
  · intro bound a
    exact Common.subtype_trans (ArrowJoin.arrow_mono _ _ (lower a) (Common.subtype_refl _)) bound

open C680.FreeAxisFamily (input unitTy row)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem actual_least (key : Nat) (out : Computation) :
    Declarative (input key 0 0) out ↔ Subtype (arrow envelopeDomain empty unitTy (row key)) out.1 := by
  refine (C680.FreeAxisFamily.family_exact key 0 0 out).trans ?_
  refine Iff.trans ?_ (least out.1 unitTy empty (row key))
  exact ⟨fun all a => all (fun _ => a),fun all ls => all (ls 0)⟩

end Yulang.I143.C681.FullySharedEnvelope
