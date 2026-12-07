import Yulang.I143FreshRootRemoval688

/-! An adaptive source template keeps all of its original variable
correlations. One fresh test suffices to remove a meet with one of those
variables for the upper comparison, even through arbitrary polarity reversals
that are already covered by the certified template. -/
namespace Yulang.I143.C688.AdaptiveMeet
open Yulang.I143.C687
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C679.NoFiniteProbes (tagged)
open C682.ModularEnvelope (Envelope)
open C684.UniversalEnvelope (Bound)

def meet (x y : Ty) : Ty := .inter x y

def bound {ι : Type} (j : ι) (F : Envelope ι) : Bound ι where
  value e := meet (e j) (F.value e)
  lower := .bottom
  upper := F.upper
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    have pr := ((Common.common_inter_is_meet (e j) (F.value e) (meet (e j) (F.value e))).mp
      (Common.subtype_refl _)).2
    exact Common.subtype_trans pr (F.brackets e).2
  transfer d r Q := by
    constructor
    · intro all
      let bottom : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro ctx o _
      exact (producerLeAt_iff_probe _ _ _).mp (all bottom) ctx o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      let fresh := next (tags Q)
      let test : ι → Ty := fun _ => tagged fresh
      have witness := all test
      have check := next_fresh (tags Q)
      exact (F.transfer d r Q fresh check).2 (FreshRootRemoval.drop Q _ d r fresh check witness)

theorem exact_lower {ι : Type} (j : ι) (F : Envelope ι) (T : Ty) :
    (∀ e, Subtype T (meet (e j) (F.value e))) ↔ Subtype T .bottom :=
  (bound j F).lower_exact T

theorem exact_upper {ι : Type} (j : ι) (F : Envelope ι) (T : Ty) :
    (∀ e, Subtype (meet (e j) (F.value e)) T) ↔ Subtype F.upper T :=
  (bound j F).upper_exact T

open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm)
open C684.UniversalPiece (Piece)

variable {α : Type} {n : Nat}

def piece (j : Fin n) (p : C683.SpinePiece.Piece n α) : Piece n α where
  term := .inter (.var (.inr j)) p.term
  pol b := if b then p.pol true else .bottom
  den e := bound j (p.den e)
  interp e ls := by
    simp only [TyTerm.eval,p.interp]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,p.hi]; rfl

def direct (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) rest => do
    let p ← C683.SpinePiece.parse rest
    pure ⟨piece j p.val,by simp only [piece,p.property]⟩
  | _ => none

def decode (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (CrossDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ => match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

def entry : C683.Pipeline.Entry := CertifiedCellResume.entry CrossDecoder.entry decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check CrossDecoder.entry decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback CrossDecoder.entry decode s

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true)
    (out : CommonEffectRequestGeneration.Computation) :
    Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩

end Yulang.I143.C688.AdaptiveMeet
