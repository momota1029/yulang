import Yulang.I143OpenMeetMerge683

/-! A fresh shared tag cannot certify a general lattice closure of the current
envelope interface. This obstruction is to the transfer strategy, not to
the existence of principal bounds or any future solver. -/
namespace Yulang.I143.C683.TagBarrier

open C682.ModularEnvelope (Envelope)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C679.NoFiniteProbes (tagged)
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)

def rigid : Ty := Common.arrow .top Common.rowEmpty (.base .bool) Common.rowEmpty
def coarse : T := .arrow .top Common.rowEmpty .top Common.rowEmpty
def witness (ls : Unit → Ty) : Ty := .union (ls ()) rigid

private theorem feed (k : Nat) :
    ProducerLeAt rowLe 0 coarse (Common.observeTy 1 (witness (fun _ => tagged k))) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  change ProbeAt rowLe 0 e (.union (.variant k (.base .bool)) (.arrow .top Common.rowEmpty (.base .bool) Common.rowEmpty)) o at h
  cases o <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep,coarse]

private theorem impossible : ¬ ProducerLeAt rowLe 0 coarse (Common.observeTy 1 (witness (fun _ => rigid))) := by
  intro h
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have p := (producerLeAt_iff_probe _ _ _).mp h e (.arrowResult (.base .bool))
  change ProbeAt rowLe 0 e (.union (.arrow .top Common.rowEmpty (.base .bool) Common.rowEmpty)
    (.arrow .top Common.rowEmpty (.base .bool) Common.rowEmpty)) (.arrowResult (.base .bool)) →
    ProbeAt rowLe 0 e coarse (.arrowResult (.base .bool)) at p
  simp [ProbeAt,ProbeStep,MaskedProbeStep,coarse] at p

theorem no_shared_tag_envelope : ¬ ∃ p : Envelope Unit, p.value = witness := by
  rintro ⟨p,eq⟩
  have seed : ProducerLeAt rowLe 0 coarse
      (Common.observeTy 1 (p.value (fun _ => tagged 0))) := by rw [eq]; exact feed 0
  have fresh : 0 ∉ tags coarse := by decide
  have low := (p.transfer 1 0 coarse 0 fresh).1 seed
  have step := (p.brackets (fun _ => rigid)).1
  rw [eq] at step
  apply impossible
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  exact (producerLeAt_iff_probe _ _ _).mp low e o
    ((producerLeAt_iff_probe _ _ _).mp (step 1 0) e o h)

end Yulang.I143.C683.TagBarrier
