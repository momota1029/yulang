import Yulang.GeneralDeclarativeI65I74SurfaceGroupedSelectionActual593
import Yulang.GeneralDeclarativeI65I74SurfaceLinkSeparationActual592

/-! An unrelated where is outside the real Keep selection's coverage.
The grouped result does not erase the need for full tape provenance. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 SurfaceA1Goal570.Positive S2 S2.S3 S2.S3.Acceptance589

theorem deleting_an_owner_outside_a_link_packet_keeps_its_checked_data
    {f : File} {q : Nat} {t : Tape} {cs : List (List Address)} {a : Link}
    (external : ∀ ds ∈ cs, ∀ d ∈ ds, a.owner ≠ d.1) :
    record f q (dropOneLink t a) cs = record f q t cs := by
  unfold record
  congr 1
  apply List.map_eq_map_iff.mpr
  intro ds group
  unfold fiberView
  apply List.map_eq_map_iff.mpr
  intro d visited
  rw [dropping_a_link_of_another_owner_keeps_this_fiber _ _ _ _ (external ds group d visited)]

def keepOccurrenceSites : List Address := [(10,.methodRole),(10,.receiverSource)]
def keepBindingSites : List Address :=
  [(8,.implRole),(8,.whereRole),(8,.whereBinder),(9,.selfCallee),(9,.selfArgument)]

theorem keep_coverage_uses_two_different_owner_groups {a : ItemOrigin}
    (item : a = .earlierReturn 9 "loop" "n" 0) :
    ∀ d ∈ chosenSites 10 writtenKeepReport a, d ∈ keepOccurrenceSites ∨ d ∈ keepBindingSites := by
  subst a
  change ∀ d ∈ keepOccurrenceSites ++ keepBindingSites, _ ∨ _
  exact fun _ h => List.mem_append.mp h

theorem actual_keep_groups_pass_after_unrelated_where_deletion_without_authenticating_all_links :
    ∃ (t : Tape) (p : TypedPrefix) (st : Stage),
      let cut := dropOneLink t unselectedWhereInKeep
      let j := record captureFile 10 t [keepOccurrenceSites,keepBindingSites]
      OriginalPositiveLinkReplay captureFile 10 writtenKeepReport captureCall t p st 7 "Keep" ∧
      join (record captureFile 10 t [keepOccurrenceSites])
        (record captureFile 10 t [keepBindingSites]) = some j ∧
      check captureFile 10 cut [keepOccurrenceSites,keepBindingSites] j = true ∧
      SelectedLinkReceipt cut 10 st writtenKeepReport p.call.item 7 ∧
      checkLinkField captureFile cut = false := by
  obtain ⟨t,p,st,replay,result,_,_,fails,_⟩ :=
    genuine_keep_receipt_survives_an_unselected_where_deletion_but_the_tape_does_not
  obtain ⟨t',p',st',replay',item'⟩ := genuine_keep_application_has_all_selected_link_and_byte_evidence
  have sameT := Option.some.inj (replay.tapeOut.symm.trans replay'.tapeOut)
  subst t'
  have sameP := Option.some.inj (replay.typed.symm.trans replay'.typed)
  subst p'
  have disjoint : ∀ ds ∈ [keepOccurrenceSites,keepBindingSites],
      ∀ d ∈ ds, unselectedWhereInKeep.owner ≠ d.1 := by
    intro ds h d inner
    rcases List.mem_cons.mp h with eq | tail
    · subst ds
      intro bad
      have y := List.mem_map.mpr ⟨d,inner,bad.symm⟩
      exact (by decide : (6 : Nat) ∉ [10,10]) y
    · have eq := List.mem_singleton.mp tail
      subst ds
      intro bad
      have y := List.mem_map.mpr ⟨d,inner,bad.symm⟩
      exact (by decide : (6 : Nat) ∉ [8,8,8,9,9]) y
  have eq := deleting_an_owner_outside_a_link_packet_keeps_its_checked_data
    (f := captureFile) (q := 10) (t := t) disjoint
  have readCut := record_passes captureFile 10 (dropOneLink t unselectedWhereInKeep)
    [keepOccurrenceSites,keepBindingSites]
  rw [eq] at readCut
  have viaPacket := actual_positive_replay_can_use_separately_verified_groups replay
    (record_passes captureFile 10 t [keepOccurrenceSites])
    (record_passes captureFile 10 t [keepBindingSites])
    (join_records captureFile 10 t [keepOccurrenceSites] [keepBindingSites]) readCut
    (keep_coverage_uses_two_different_owner_groups item')
  exact ⟨t,p,st,replay,join_records ..,readCut,viaPacket,fails⟩

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
