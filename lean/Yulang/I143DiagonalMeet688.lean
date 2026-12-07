import Yulang.I143SameArrowBarrier688

/-! When two authored templates coincide at the same fresh valuation and
have the same endpoint, the meet has that exact endpoint. This does not
identify any two source variables at other valuations. -/
namespace Yulang.I143.C688.DiagonalMeet
open Common (Ty rowLe)
open CommonFinite (producerLeAt_iff_probe)
open C679.NoFiniteProbes (tagged)
open C682.NestedEnvelope (Template)
open C682.ModularEnvelope (template)
open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm)
open PolarEnvelope (Cert)
open PolarMeet (Piece)

variable {ι : Type} {n : Nat} {α : Type}

def merge (p : Bool) (a b : Cert ι p)
    (same : ∀ j, a.value (fun _ => tagged j) = b.value (fun _ => tagged j))
    (bounds : a.bound = b.bound) : Cert ι p where
  value e := .inter (a.value e) (b.value e)
  bound := a.bound
  ordered e := by
    cases p
    · apply (Common.common_inter_is_meet _ _ _).mpr
      exact ⟨a.ordered e,bounds.symm ▸ b.ordered e⟩
    · have left := ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl (.inter (a.value e) (b.value e)))).1
      exact Common.subtype_trans left (a.ordered e)
  transfer d r Q tag abs h := by
    let e : ι → Ty := fun _ => tagged tag
    apply a.transfer d r Q tag abs
    cases p
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro en o yes
      exact (producerLeAt_iff_probe _ _ _).mp h en o ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl yes))
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro en o yes
      have both := (CommonFinite.probeAt_inter _ _ _ _).mp ((producerLeAt_iff_probe _ _ _).mp h en o yes)
      change CommonFinite.ProbeAt rowLe r en (Common.observeTy d (a.value e)) o
      rw [← same tag] at both
      exact both.elim id id

def diagonal (j : Fin n) : C683.SpinePiece.Piece n α :=
  C683.SpinePiece.fn
    (C683.SpinePiece.reuse (.basic (.hole j)))
    (C683.SpinePiece.reuse (.basic (.hole j))) .empty .empty

def source (p : Bool) (j k : Fin n) : Piece p n α where
  term := .inter (diagonal (α := α) j).term (diagonal (α := α) k).term
  cut := (diagonal (α := α) j).pol p
  den e := merge p (PolarEnvelope.fromBoth ((diagonal (α := α) j).den e) p)
    (PolarEnvelope.fromBoth ((diagonal (α := α) k).den e) p)
    (by cases p <;> exact fun _ => rfl) (by cases p <;> rfl)
  read e ls := by cases p <;> rfl
  cut_eq e := by cases p <;> first | exact (diagonal j).low e | exact (diagonal j).hi e

end Yulang.I143.C688.DiagonalMeet
