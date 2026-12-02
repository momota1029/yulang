import Yulang.GeneralDeclarativeI65I74SurfaceGroupedSelection593
import Yulang.GeneralDeclarativeI65I74SurfaceOriginalFileLinkActual592
import Yulang.GeneralDeclarativeI65I74SurfaceGroupedLinkContrast593

/-! Both halves of a real where selection are nonempty. The actual
written implementation declaration is 6, not its registry ordinal 2. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 SurfaceA1Goal570.Positive S2 S2.S3 S2.S3.Acceptance589

theorem seed_coverage_reads_both_nonempty_groups {a : ItemOrigin}
    (item : a = .writtenEnum 0 "seed" "one") :
    ∀ d ∈ chosenSites 10 writtenSeedReport a, d ∈ seedPrefixSites ∨ d ∈ seedWhereSites := by
  subst a
  change ∀ d ∈ seedPrefixSites ++ seedWhereSites, _ ∨ _
  exact fun _ h => List.mem_append.mp h

theorem seed_selection_uses_a_genuine_checked_composition :
    ∃ (t : Tape) (p : TypedPrefix) (st : Stage),
      OriginalPositiveLinkReplay seedFile 10 writtenSeedReport seedCall t p st 5 "ShowPack" ∧
      ∃ left right j : Pieces,
        check seedFile 10 t [seedPrefixSites] left = true ∧
        check seedFile 10 t [seedWhereSites] right = true ∧
        join left right = some j ∧
        check seedFile 10 t [seedPrefixSites,seedWhereSites] j = true ∧
        (∀ d ∈ chosenSites 10 writtenSeedReport p.call.item,
          d ∈ seedPrefixSites ∨ d ∈ seedWhereSites) ∧
        SelectedLinkReceipt t 10 st writtenSeedReport p.call.item 5 := by
  obtain ⟨t,p,st,replay,item⟩ := genuine_seed_application_has_all_selected_link_and_byte_evidence
  let a := record seedFile 10 t [seedPrefixSites]
  let b := record seedFile 10 t [seedWhereSites]
  let j := record seedFile 10 t [seedPrefixSites,seedWhereSites]
  have left : check seedFile 10 t [seedPrefixSites] a = true := record_passes ..
  have right : check seedFile 10 t [seedWhereSites] b = true := record_passes ..
  have jo : join a b = some j := join_records seedFile 10 t [seedPrefixSites] [seedWhereSites]
  have same : check seedFile 10 t [seedPrefixSites,seedWhereSites] j = true := record_passes ..
  have cover := seed_coverage_reads_both_nonempty_groups item
  exact ⟨t,p,st,replay,a,b,j,left,right,jo,same,cover,
    actual_positive_replay_can_use_separately_verified_groups replay left right jo same cover⟩

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
