import Yulang.I143DualPiece684

namespace Yulang.I143.C684.CompactProfile
open C683 DualPiece
open Common (Ty rowLe)
open CommonFinite (ProbeAt MaskedProbeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open CommonEffectRequestGeneration (Computation)
variable {n : Nat} {α : Type}

def Same (a b : Bool → List Nat) : Prop := ∀ opt l, l ∈ a opt ↔ l ∈ b opt

theorem masked_reindex (p q : Bool → Nat → T) (a b : Bool → List Nat) (same : Same a b)
    (r : Nat) (e : E) (hidden : List Nat) (o : O)
    (point : ∀ opt l, l ∈ a opt → ∀ o, ProbeAt rowLe r e (p opt l) o ↔ ProbeAt rowLe r e (q opt l) o) :
    MaskedProbeAt rowLe r e hidden (DualChannels.surface p (a false) (a true)) o ↔
      MaskedProbeAt rowLe r e hidden (DualChannels.surface q (b false) (b true)) o := by
  unfold DualChannels.surface
  rw [SplitChannels.mask_inter,SplitChannels.mask_inter,OptionalOnly.mask_union,OptionalOnly.mask_union]
  exact or_congr
    (WidthUnionView.mask_agree false _ _ (same false) _ _ r e hidden o (point false))
    (and_congr (WidthUnionView.mask_agree true _ _ (same true) _ _ r e hidden o (point true)) Iff.rfl)

theorem reindex (p q : Bool → Nat → Ty) (a b : Bool → List Nat) (same : Same a b)
    (point : ∀ opt l, l ∈ a opt → p opt l = q opt l) :
    Common.Equivalent (DualChannels.concrete p (a false) (a true))
      (DualChannels.concrete q (b false) (b true)) := by
  have h (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (DualChannels.concrete p (a false) (a true))) o ↔
        ProbeAt rowLe r e (Common.observeTy d (DualChannels.concrete q (b false) (b true))) o := by
    cases d with
    | zero =>
      rw [DualChannels.observe_zero,DualChannels.observe_zero]
      have k := masked_reindex (fun _ _ => .bottom) (fun _ _ => .bottom) a b same r e [] o
        (fun _ _ _ _ => Iff.rfl)
      cases r <;> exact k
    | succ d =>
      rw [DualChannels.observe_succ,DualChannels.observe_succ]
      have k := masked_reindex (fun opt l => Common.observeTy d (p opt l))
        (fun opt l => Common.observeTy d (q opt l)) a b same r e [] o
        (fun opt l mem x => by rw [point opt l mem])
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o x => (h d r e o).mpr x),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o x => (h d r e o).mp x)⟩

def compact (s : Layout n α) : Layout n α where
  keys opt := (s.keys opt).eraseDups
  cells := s.cells
  coherent e ls l hm hc :=
    s.coherent e ls l (List.mem_eraseDups.mp hm) (List.mem_eraseDups.mp hc)

theorem compact_exact (s : Layout n α) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent ((s.env e).value ls) (((compact s).env e).value ls) := by
  change Common.Equivalent
    (DualChannels.concrete (s.values e ls) (s.keys false) (s.keys true))
    (DualChannels.concrete (s.values e ls) ((compact s).keys false) ((compact s).keys true))
  apply reindex _ _ s.keys (compact s).keys (fun _ _ => List.mem_eraseDups.symm)
  intro _ _ _
  rfl

def compactSource (s : Source n α) : Source n α where
  code := s.code
  normal := compact s.normal
  view e ls := Common.equivalent_trans (s.view e ls) (compact_exact s.normal e ls)

end Yulang.I143.C684.CompactProfile
