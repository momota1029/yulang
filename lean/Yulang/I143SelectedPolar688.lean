import Yulang.I143HeadedDecoder688

/-! The upper side of a selected-local meet uses fresh-root removal.
Its lower side uses the same chosen fresh atom only, not an unattained
arbitrary solve. Thus this form can safely appear inside another polarity. -/
namespace Yulang.I143.C688.SelectedPolar
open Yulang.I143.C687
open Common (Ty rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.AdaptiveTags (tags)
open C679.NoFiniteProbes (tagged)
open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm)
open PolarEnvelope (Cert)
open PolarMeet (Piece)

variable {ι : Type} {n : Nat} {α : Type}

def selected (j : ι) (F : Cert ι true) : (p : Bool) → Cert ι p
  | true =>
    { value e := .inter (e j) (F.value e)
      bound := F.bound
      ordered e := by
        have h := ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl (.inter (e j) (F.value e)))).2
        exact Common.subtype_trans h (F.ordered e)
      transfer d r Q tag abs h := F.transfer d r Q tag abs (FreshRootRemoval.drop Q _ d r tag abs h) }
  | false =>
    { value e := .inter (e j) (F.value e)
      bound := .bottom
      ordered _ := CommonEffectTypeNormalisation.bottom_subtype _
      transfer d r Q tag abs h := by
        have only : ProducerLeAt rowLe r Q (Common.observeTy d (tagged tag)) := by
          apply (producerLeAt_iff_probe _ _ _).mpr
          intro e o p
          exact (producerLeAt_iff_probe _ _ _).mp h e o ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl p))
        rw [C681.CandidateCheck.chosen_tag] at only
        exact C681.FreshUniversal.lower_from_fresh _ _ _ _ _ abs only }

def piece (j : Fin n) (v : Piece true n α) (p : Bool) : Piece p n α where
  term := .inter (.var (.inr j)) v.term
  cut := if p then v.cut else .bottom
  den e := selected j (v.den e) p
  read e ls := by cases p <;> simp only [TyTerm.eval,v.read] <;> rfl
  cut_eq e := by cases p <;> first | rfl | exact v.cut_eq e

end Yulang.I143.C688.SelectedPolar
