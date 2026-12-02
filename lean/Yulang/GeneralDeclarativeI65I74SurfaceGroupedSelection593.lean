import Yulang.GeneralDeclarativeI65I74SurfaceGroupedLinkEvidence593
import Yulang.GeneralDeclarativeI65I74SurfaceOriginalFileLinkBoundary592
import Yulang.GeneralDeclarativeI65I74SurfaceSelectedLinkSupport592

/-! Checked partial transport of the C592 selection dependency. No new
claims on the unchecked tape fields or on admission of a supplied tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 S2 S2.S3

theorem selected_receipt_can_read_composed_verified_groups
    {f : File} {q : Nat} {t u : Tape} {cs : List (List Address)} {a : Pieces}
    {st : Stage} {r : SelectedReport} {item : ItemOrigin} {role : Nat}
    (ht : check f q t cs a = true) (hu : check f q u cs a = true)
    (enough : ∀ d ∈ chosenSites q r item, ∃ ds ∈ cs, d ∈ ds) :
    SelectedLinkReceipt t q st r item role ↔ SelectedLinkReceipt u q st r item role := by
  apply selected_link_receipt_only_reads_the_listed_fibers
  intro i site member
  obtain ⟨ds,group,addr⟩ := enough (i,site) member
  exact common_verified_piece_preserves_fiber ht hu group addr

/-- A structural check on no demanded groups cannot transport an
actual selection: its original method site already needs coverage. -/
theorem selected_packet_requires_the_original_method_site
    {q : Nat} {r : SelectedReport} {item : ItemOrigin} {cs : List (List Address)}
    (coverage : ∀ d ∈ chosenSites q r item, ∃ ds ∈ cs, d ∈ ds) :
    ∃ ds ∈ cs, (q,.methodRole) ∈ ds :=
  coverage (q,.methodRole) (by simp [chosenSites])

theorem empty_group_partition_cannot_cover_a_selection
    (q : Nat) (r : SelectedReport) (item : ItemOrigin) :
    ¬ (∀ d ∈ chosenSites q r item, ∃ ds ∈ ([] : List (List Address)), d ∈ ds) := by
  intro cover
  obtain ⟨_,bad,_⟩ := selected_packet_requires_the_original_method_site cover
  exact List.not_mem_nil bad

theorem actual_positive_replay_can_use_separately_verified_groups
    {f : File} {q : Nat} {r : SelectedReport} {c : Call} {t u : Tape} {p : TypedPrefix}
    {st : Stage} {role : Nat} {name : String} {xs ys : List Address} {a b j : Pieces}
    (replay : OriginalPositiveLinkReplay f q r c t p st role name)
    (left : check f q t [xs] a = true) (right : check f q t [ys] b = true)
    (joined : join a b = some j) (candidate : check f q u [xs,ys] j = true)
    (coverage : ∀ d ∈ chosenSites q r p.call.item, d ∈ xs ∨ d ∈ ys) :
    SelectedLinkReceipt u q st r p.call.item role := by
  have oneA : a.groups.length = 1 := by rw [check_is_exact.mp left]; rfl
  have both := (joined_single_chunks_iff_both_read_back joined oneA).mpr ⟨left,right⟩
  refine (selected_receipt_can_read_composed_verified_groups both candidate ?_).mp replay.selectionUses
  intro d member
  rcases coverage d member with h | h
  · exact ⟨xs,List.mem_cons_self,h⟩
  · exact ⟨ys,List.mem_cons_of_mem _ List.mem_cons_self,h⟩

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
