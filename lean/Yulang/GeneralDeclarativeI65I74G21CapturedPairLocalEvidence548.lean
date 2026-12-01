import Yulang.GeneralDeclarativeI65I74G21PackedCaptureSlotEvidence548
import Yulang.GeneralDeclarativeI65I74G21DisjointCapturedEffectBundle545
import Yulang.GeneralDeclarativeI65I74G21FiniteSupportEffectProfiles545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.CaptureEvidence548

abbrev EffectOccurrencePair := List Common.Occurrence × List Common.Occurrence

def occurrencePairRows (p : EffectOccurrencePair) : Rows := supportRows [p.1,p.2]

structure LocalCaptureEvidence (seed : AuthoredAssignment541) (k : CapturedArrow) where
  rows : EffectOccurrencePair
  exactCapture : k.assigns seed (occurrencePairRows rows)

abbrev CertifiedLocalCapture (seed : AuthoredAssignment541) := Sigma (LocalCaptureEvidence seed)

def packedLocalSupportTable {seed : AuthoredAssignment541}
    (entries : List (CertifiedLocalCapture seed)) : List (List Common.Occurrence) :=
  packSlots (entries.map fun x => x.2.rows)

theorem a_fixed_capture_depends_only_on_its_two_actual_effect_slots
    (k : CapturedArrow) (seed : AuthoredAssignment541) (f g : Rows)
    (incoming : f 0 = g 0) (outgoing : f 1 = g 1) : k.assigns seed f ↔ k.assigns seed g := by
  unfold CapturedArrow.assigns
  rw [incoming,outgoing]

theorem reindexing_absolute_effect_slots_preserves_the_whole_original_capture_assertion
    (seed : AuthoredAssignment541) (ks : List CapturedArrow) (f g : Rows) (off next : Nat)
    (same : ∀ n, f (off+n) = g (next+n)) :
    knownCapturedEffects seed f off ks ↔ knownCapturedEffects seed g next ks := by
  induction ks generalizing off next with
  | nil => rfl
  | cons k rest ih =>
    change (k.assigns seed (fun n => f (off+n)) ∧ knownCapturedEffects seed f (off+2) rest) ↔
      (k.assigns seed (fun n => g (next+n)) ∧ knownCapturedEffects seed g (next+2) rest)
    exact and_congr (a_fixed_capture_depends_only_on_its_two_actual_effect_slots k seed _ _ (same 0) (same 1))
      (ih (off+2) (next+2) (fun n => by simpa only [Nat.add_assoc] using same (2+n)))

theorem assembling_certified_local_pairs_yields_all_actual_fixed_effect_facts
    (seed : AuthoredAssignment541) (entries : List (CertifiedLocalCapture seed)) :
    knownCapturedEffects seed (supportRows (packedLocalSupportTable entries)) 0
      (entries.map Sigma.fst) := by
  induction entries with
  | nil => exact True.intro
  | cons e rest ih =>
    let left := e.2.rows.1
    let right := e.2.rows.2
    let all := packedLocalSupportTable rest
    change e.1.assigns seed (fun n => supportRows (left::right::all) (0+n)) ∧
      knownCapturedEffects seed (supportRows (left::right::all)) (0+2) (rest.map Sigma.fst)
    refine ⟨?_,?_⟩
    · exact (a_fixed_capture_depends_only_on_its_two_actual_effect_slots e.1 seed
        (occurrencePairRows e.2.rows) _ rfl rfl).mp e.2.exactCapture
    · exact (reindexing_absolute_effect_slots_preserves_the_whole_original_capture_assertion
        seed (rest.map Sigma.fst) (supportRows (left::right::all)) (supportRows all) 2 0
        (fun n => by
          unfold supportRows
          rw [Nat.zero_add,reading_a_tail_of_two_slots_does_not_rename_any_earlier_index])).mpr ih

theorem every_local_capture_uses_two_distinct_slots_even_if_its_name_repeats
    {seed : AuthoredAssignment541} (entries : List (CertifiedLocalCapture seed)) :
    (packedLocalSupportTable entries).length = 2*entries.length := by
  simpa only [packedLocalSupportTable,List.length_map] using
    each_certified_capture_occupies_exactly_two_row_slots (entries.map fun e => e.2.rows)

end Yulang.G21OriginalKind535.FixedEffect545
