import Yulang.I143DualChannels684

/-! Exact comparisons for both producer directions. Payload demands are
proved channel by channel, including unconstrained optional labels. -/
namespace Yulang.I143.C684.DualChannels
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open Yulang.I143.C682
open SplitChannels (Tracks)

private theorem classify (o : O) : (∃ opt l p, o = FieldChannels.wrap opt l p) ∨
    ∀ opt l p, o ≠ FieldChannels.wrap opt l p :=
  (Classical.em _).elim Or.inl (fun hn => Or.inr (fun opt l p h => hn ⟨opt,l,p,h⟩))

theorem target (Q : T) (p : Bool → Nat → T) (m c : List Nat)
    (r : Nat) (fit : Fit p m c r) :
    ProducerLeAt rowLe r Q (surface p m c) ↔
      ProducerLeAt rowLe r Q (surface (fun _ _ => .top) m c) ∧
      ∀ l opt, Tracks m c opt l → ProducerLeAt rowLe r (FieldChannels.view l Q opt) (p opt l) := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    have test (l : Nat) (opt : Bool) (seen : Tracks m c opt l) :=
      (FieldChannels.view_exact l Q (p opt l) r opt).mp (fun e o a =>
        probe e _ ((channel p m c l r fit e opt o seen).mpr a))
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l opt h => (test l opt h).2⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · have pass := (channel (fun _ _ => .top) m c l r (fit_constant _ _ _ _) e opt k on).mp seen
        have eq : k = .trivial := by cases r <;> cases k <;> first | rfl | contradiction
        subst k
        exact (FieldChannels.view_exact l Q (p opt l) r opt).mpr (test l opt on) e .trivial
          (CommonFinite.probeAt_trivial _ _)
      · exact probe e _ ((off_channel (fun _ _ => .top) p m c l r (fit_constant _ _ _ _) fit e opt k on).mp seen)
    · exact probe e o ((other _ _ m c r e o off).mp seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    have gate (l : Nat) (opt : Bool) (seen : Tracks m c opt l) : FieldChannels.parts l Q [] opt ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((FieldChannels.view_probe l Q r e opt .trivial).mp
        (probe e _ ((channel (fun _ _ => .top) m c l r (fit_constant _ _ _ _) e opt .trivial seen).mpr (CommonFinite.probeAt_trivial _ _)))).1
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (FieldChannels.view_exact l Q (p opt l) r opt).mpr ⟨gate l opt on,agree l opt on⟩ e k
          ((channel p m c l r fit e opt k on).mp seen)
      · exact probe e _ ((off_channel p (fun _ _ => .top) m c l r fit (fit_constant _ _ _ _) e opt k on).mp seen)
    · exact probe e o ((other _ _ m c r e o off).mp seen)

theorem source (Q : T) (p : Bool → Nat → T) (m c : List Nat)
    (r : Nat) (fit : Fit p m c r) :
    ProducerLeAt rowLe r (surface p m c) Q ↔
      ProducerLeAt rowLe r (surface (fun _ _ => .bottom) m c) Q ∧
      ∀ l opt, Tracks m c opt l → FieldChannels.demand l Q (p opt l) r opt := by
  constructor
  · intro h
    have probe := (producerLeAt_iff_probe _ _ _).mp h
    refine ⟨(producerLeAt_iff_probe _ _ _).mpr ?_,fun l opt on =>
      (FieldChannels.demand_exact l Q (p opt l) r opt).mp (fun e o seen =>
        (channel p m c l r fit e opt o on).mp (probe e _ seen))⟩
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (channel (fun _ _ => .bottom) m c l r (fit_constant _ _ _ _) e opt k on).mpr (CommonFinite.probeAt_bottom _ _)
      · exact (off_channel p (fun _ _ => .bottom) m c l r fit (fit_constant _ _ _ _) e opt k on).mp (probe e _ seen)
    · exact (other _ _ m c r e o off).mp (probe e o seen)
  · rintro ⟨base,agree⟩
    have probe := (producerLeAt_iff_probe _ _ _).mp base
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rcases classify o with ⟨opt,l,k,rfl⟩ | off
    · by_cases on : Tracks m c opt l
      · exact (channel p m c l r fit e opt k on).mpr
          ((FieldChannels.demand_exact l Q (p opt l) r opt).mpr (agree l opt on) e k seen)
      · exact (off_channel (fun _ _ => .bottom) p m c l r (fit_constant _ _ _ _) fit e opt k on).mp (probe e _ seen)
    · exact (other _ _ m c r e o off).mp (probe e o seen)


end Yulang.I143.C684.DualChannels
