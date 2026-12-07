import Yulang.I143DirectionalResume684
import Yulang.I143TagBarrier683

/-! A genuinely opposite use of the same captured local still invalidates
the old single-tag lower transfer. This does not rule out other witnesses. -/
namespace Yulang.I143.C684.ConflictTag
open C682.ModularEnvelope (Envelope)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C679.NoFiniteProbes (tagged)
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C683.TagBarrier (rigid coarse)

def family (v : Fin 2 → Ty) : Ty :=
  .union (v 0) (Common.arrow (v 0) Common.rowEmpty (v 1) Common.rowEmpty)

def matching : Fin 2 → Ty := Fin.cases rigid (fun _ => .base .bool)

theorem attained_top : Common.Subtype .top (family (fun _ => .top)) :=
  ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1

private theorem feed (k : Nat) :
    ProducerLeAt rowLe 0 coarse (Common.observeTy 1 (family (fun _ => tagged k))) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  change ProbeAt rowLe 0 e
    (.union (.variant k (.base .bool))
      (.arrow (Common.observeTy 0 (tagged k)) Common.rowEmpty
        (Common.observeTy 0 (tagged k)) Common.rowEmpty)) o at h
  cases o <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep,coarse]

private theorem impossible :
    ¬ ProducerLeAt rowLe 0 coarse (Common.observeTy 1 (family matching)) := by
  intro h
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have p := (producerLeAt_iff_probe _ _ _).mp h e (.arrowResult (.base .bool))
  change ProbeAt rowLe 0 e
    (.union (.arrow .top Common.rowEmpty (.base .bool) Common.rowEmpty)
      (.arrow (Common.observeTy 0 rigid) Common.rowEmpty (.base .bool) Common.rowEmpty))
    (.arrowResult (.base .bool)) →
      ProbeAt rowLe 0 e coarse (.arrowResult (.base .bool)) at p
  simp [ProbeAt,ProbeStep,MaskedProbeStep,coarse] at p

theorem no_shared_tag_envelope : ¬ ∃ a : Envelope (Fin 2), a.value = family := by
  rintro ⟨a,eq⟩
  have seed : ProducerLeAt rowLe 0 coarse (Common.observeTy 1 (a.value (fun _ => tagged 0))) := by
    rw [eq]
    exact feed 0
  have fresh : 0 ∉ tags coarse := by decide
  have low := (a.transfer 1 0 coarse 0 fresh).1 seed
  have step := (a.brackets matching).1
  rw [eq] at step
  apply impossible
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  exact (producerLeAt_iff_probe _ _ _).mp low e o
    ((producerLeAt_iff_probe _ _ _).mp (step 1 0) e o h)

end Yulang.I143.C684.ConflictTag
