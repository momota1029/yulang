import Yulang.GeneralDeclarativeI65I74OriginalWhereClause507
import Yulang.GeneralDeclarativeI65I74OriginalFixedHead507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open SourceSupport502

/-- Use exactly the old binder check and construct both old wire subpackets.
This function neither obtains nor grants authority for the given site. -/
def findDeclaredCorrelationAtOriginalFrame507 {p : FullProblem} (a : G06OriginalSite498 p) :
    Option (List Nat) :=
  if checkOriginalG06Binder499 a then do
    let hs ← findHeadAtOriginalFrame507 a
    let ws ← findOriginalWhereClause507 a
    pure (encodeG06SourcePacket499 (encodeG06MixedList499 hs) (encodeG06WhereList499 ws))
  else none

theorem returned_original_correlation_packet_passes_unchanged_nat_checker507
    {p : FullProblem} {a : G06OriginalSite498 p} {token : List Nat}
    (h : findDeclaredCorrelationAtOriginalFrame507 a = some token) :
    checkG06ExactCorrelationNat499 a token = true := by
  unfold findDeclaredCorrelationAtOriginalFrame507 at h
  split at h
  · rename_i binder
    change (Option.bind _ (fun hs => Option.bind _ (fun ws =>
      some (encodeG06SourcePacket499 (encodeG06MixedList499 hs) (encodeG06WhereList499 ws))))) = _ at h
    obtain ⟨hs,hh,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws,hw,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have parse := g06_mixed_list_codec_round_trip499 hs [] (encodeG06MixedList499 hs).length (Nat.le_refl _)
    rw [List.append_nil] at parse
    simp [checkG06ExactCorrelationNat499,checkG06SourcePacket499,
      original_g06_packet_replays_exactly_both_subtokens499,binder,checkG06OriginalMixedHeadNat499,parse,
      checkG06OriginalWhereNat499,g06_where_nat_wire_round_trip499,
      returned_fixed_frame_head_list_passes_original_verifier507 hh,
      returned_original_where_clause_passes_at_this_same_site507 hw]
  · contradiction

/-- Unconditional for the old positive relation at a given original site.
It provides neither a model-level conflict nor authority for a site. -/
theorem constructive_original_correlation_at_fixed_frame_is_exact507
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (findDeclaredCorrelationAtOriginalFrame507 a).isSome = true ↔ G06CorrelatedRead498 a := by
  constructor
  · intro h
    obtain ⟨token,found⟩ := Option.isSome_iff_exists.mp h
    exact (g06_exact_nat_wire_is_an_unrestricted_original_correlation_iff499 a).mp
      ⟨token,returned_original_correlation_packet_passes_unchanged_nat_checker507 found⟩
  · rintro ⟨hb,hh,hw⟩
    have b := (original_g06_binder_check_keeps_all_three_capture_names499 a).mpr hb
    obtain ⟨hs,headFound⟩ := Option.isSome_iff_exists.mp
      ((fixed_frame_head_list_search_has_exact_original_meaning507 a).mpr hh)
    obtain ⟨ws,whereFound⟩ := Option.isSome_iff_exists.mp
      ((original_where_clause_search_exactly_for_the_actual_ordered_child507 a).mpr hw)
    simp [findDeclaredCorrelationAtOriginalFrame507,b,headFound,whereFound]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
