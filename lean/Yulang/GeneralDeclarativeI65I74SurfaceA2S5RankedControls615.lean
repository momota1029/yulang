import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankedBytes615
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanControls614

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S5 Childless RootReuse614

theorem ranked_gate_has_real_original_one_and_two_write_positive_calls :
    (∃ r w, physicalRanked615 Childless.Examples.actualDirect609.text.toByteArray 4 r w = true) ∧
    (∃ r w, physicalRanked615 positive.text.toByteArray 11 r w = true) := by
  simpa only [the_ranked_physical_checker_keeps_every_claim] using
    the_new_byte_gate_still_certifies_real_one_and_two_write_controls

theorem ranked_gates_reject_a_report_from_a_different_authored_call
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') :
    (physicalRanked615 b q r w = true → physicalRanked615 b q' r w' = false) ∧
    (legacyRanked615 b q r w = true → legacyRanked615 b q' r w' = false) := by
  simpa only [the_ranked_physical_checker_keeps_every_claim,the_ranked_legacy_checker_keeps_every_claim]
    using the_new_physical_and_legacy_gates_refuse_the_same_cross_occurrence_report
      (b := b) (r := r) (w := w) (w' := w') different

theorem the_ranked_s2_check_rejects_order_reversal_on_the_real_two_site_input :
    ∃ p, S2.lowerOriginalWithRankedPrefix positive.text.toByteArray 11 = some p ∧
      S2.checkRankedPrefix615 positive.text.toByteArray 11 p = true ∧
      S2.checkRankedPrefix615 positive.text.toByteArray 11
        {p with reservations := p.reservations.reverse} = false := by
  obtain ⟨p,h,_,two⟩ := S2.original_ranked_prefix_has_both_authored_kinds_at_one_real_owner
  refine ⟨p,h,?_,?_⟩
  · simp [S2.checkRankedPrefix615,h]
  · have hn (e : p = {p with reservations := p.reservations.reverse}) : False := by
      have he := congrArg (fun a : S2.Prefix => a.reservations) e
      change p.reservations = p.reservations.reverse at he
      have hs := congrArg (fun a => (a.filter (fun r : S2.Reservation => r.source == 7)).map
        (fun r => (r.kind,r.implOrdinal,r.id))) he
      simp only [List.filter_reverse,List.map_reverse,two] at hs
      cases hs
    have ne : p ≠ {p with reservations := p.reservations.reverse} := hn
    simp [S2.checkRankedPrefix615,h,ne]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
