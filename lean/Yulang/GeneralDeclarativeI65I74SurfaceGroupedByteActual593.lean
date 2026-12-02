import Yulang.GeneralDeclarativeI65I74SurfaceGroupedByteBoundary593
import Yulang.GeneralDeclarativeI65I74SurfaceGroupedSelectionActual593

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000
/-! A fixture with both authored bytes and lexical targets. Erasing
a required RHS byte child is not visible even to the full link check. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 SurfaceA1Goal570.Positive S2 S2.S3 S2.S3.Acceptance589 Provenance591

def seedCallBytes : List ByteAddress := [(10,.callRhs),(10,.receiverItem)]
def seedBodyBytes : List ByteAddress := [(6,.implMember),(6,.literalWhere),(3,.implMember)]

def dropByteChild (t : Tape) (i : Nat) (s : Site) : Tape :=
  {t with children := t.children.filter (fun a => decide (¬ (a.owner = i ∧ a.piece.site = s)))}

theorem dropped_byte_child_really_is_absent (t : Tape) (i : Nat) (s : Site) :
    (dropByteChild t i s).child i s = none := by
  unfold dropByteChild Tape.child
  apply List.find?_eq_none.mpr
  intro c mem success
  exact (of_decide_eq_true (List.mem_filter.mp mem).2) (of_decide_eq_true success)

theorem link_views_do_not_claim_to_check_the_byte_child_field
    (f : File) (q : Nat) (t : Tape) (i : Nat) (s : Site)
    (ls : List (List Address)) (p : Pieces) :
    check f q (dropByteChild t i s) ls p = check f q t ls p ∧
    checkLinkField f (dropByteChild t i s) = checkLinkField f t := ⟨rfl,rfl⟩

theorem real_seed_composes_both_views_but_rejects_a_required_missing_rhs :
    ∃ (t : Tape) (p : TypedPrefix) (st : Stage),
      let ls := [seedPrefixSites,seedWhereSites]
      let bs := [seedCallBytes,seedBodyBytes]
      let packet := record seedFile 10 t ls
      let tokens := bs.map (bytesView t)
      let drop := dropByteChild t 6 .implMember
      OriginalPositiveLinkReplay seedFile 10 writtenSeedReport seedCall t p st 5 "ShowPack" ∧
      checkJointViews seedFile 10 t ls bs packet tokens = true ∧
      SelectedLinkReceipt t 10 st writtenSeedReport p.call.item 5 ∧
      ReportTapeReads t 10 writtenSeedReport ∧
      check seedFile 10 drop ls packet = true ∧ checkLinkField seedFile drop = true ∧
      SelectedLinkReceipt drop 10 st writtenSeedReport p.call.item 5 ∧
      ¬ ReportTapeReads drop 10 writtenSeedReport ∧
      checkJointViews seedFile 10 drop ls bs packet tokens = false := by
  obtain ⟨t,p,st,real,item⟩ := genuine_seed_application_has_all_selected_link_and_byte_evidence
  let ls := [seedPrefixSites,seedWhereSites]
  let bs := [seedCallBytes,seedBodyBytes]
  let packet := record seedFile 10 t ls
  let tokens := bs.map (bytesView t)
  let cut := dropByteChild t 6 .implMember
  have live : checkJointViews seedFile 10 t ls bs packet tokens = true := by
    exact Bool.and_eq_true_iff.mpr ⟨record_passes ..,decide_eq_true rfl⟩
  have linkCover : ∀ k ∈ chosenSites 10 writtenSeedReport p.call.item, ∃ d ∈ ls, k ∈ d := by
    intro k needs
    rcases seed_coverage_reads_both_nonempty_groups item k needs with m | m
    · exact ⟨seedPrefixSites,List.mem_cons_self,m⟩
    · exact ⟨seedWhereSites,List.mem_cons_of_mem _ List.mem_cons_self,m⟩
  have byteCover : ∀ k ∈ reportByteSites 10 writtenSeedReport, ∃ d ∈ bs, k ∈ d := by
    intro k needs
    change k ∈ seedCallBytes ++ seedBodyBytes at needs
    rcases List.mem_append.mp needs with m | m
    · exact ⟨seedCallBytes,List.mem_cons_self,m⟩
    · exact ⟨seedBodyBytes,List.mem_cons_of_mem _ List.mem_cons_self,m⟩
  have reads := actual_original_positive_reads_survive_only_two_independently_covered_views
    real live live linkCover byteCover
  have kept := link_views_do_not_claim_to_check_the_byte_child_field seedFile 10 t 6 .implMember ls packet
  have stillLink : SelectedLinkReceipt cut 10 st writtenSeedReport p.call.item 5 :=
    (selected_link_receipt_only_reads_the_listed_fibers (t := t) (u := cut)
      (fun _ _ _ => rfl)).mp reads.1
  have absent : cut.child 6 .implMember = none := dropped_byte_child_really_is_absent t 6 .implMember
  have noToken : ¬ ReportTapeReads cut 10 writtenSeedReport := by
    intro j
    have right := j.2.1
    change cut.child 6 .implMember = some (bodyChild writtenSeedReport.rootBody) at right
    rw [absent] at right
    contradiction
  refine ⟨t,p,st,real,live,reads.1,reads.2,kept.1.trans (record_passes ..),
    kept.2.trans real.linksChecked,stillLink,noToken,?_⟩
  change checkJointViews seedFile 10 cut ls bs packet tokens = false
  cases h : checkJointViews seedFile 10 cut ls bs packet tokens with
  | false => rfl
  | true =>
    exfalso
    have e := jointly_verified_views_preserve_each_covered_byte_child live h
      (ds := seedBodyBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
      (d := (6,.implMember)) List.mem_cons_self
    have lhs := reads.2.2.1
    change t.child 6 .implMember = some (bodyChild writtenSeedReport.rootBody) at lhs
    change t.child 6 .implMember = cut.child 6 .implMember at e
    rw [lhs,absent] at e
    contradiction

/-- Conversely, changing only archived links does not touch the
token-child observations used by the already established source report. -/
theorem report_bytes_do_not_read_the_link_field (t : Tape) (a : Link) (q : Nat)
    (r : SelectedReport) :
    ReportTapeReads (dropOneLink t a) q r ↔ ReportTapeReads t q r :=
  written_byte_receipt_reads_only_the_declared_addresses (fun _ _ => rfl)

theorem actual_seed_byte_reads_survive_required_where_link_deletion_but_the_joint_check_does_not :
    ∃ (t : Tape) (p : TypedPrefix) (st : Stage),
      let ls := [seedPrefixSites,seedWhereSites]
      let bs := [seedCallBytes,seedBodyBytes]
      let cut := dropOneLink t ⟨6,.whereBinder,6⟩
      OriginalPositiveLinkReplay seedFile 10 writtenSeedReport seedCall t p st 5 "ShowPack" ∧
      ReportTapeReads cut 10 writtenSeedReport ∧
      checkJointViews seedFile 10 cut ls bs
        (record seedFile 10 t ls) (bs.map (bytesView t)) = false := by
  obtain ⟨t,p,st,real,_,_,_,_,binder,_,_⟩ :=
    actual_seed_role_and_binder_targets_are_not_the_selected_leaf_positions
  let a : Link := ⟨6,.whereBinder,6⟩
  let cut := dropOneLink t a
  let ls := [seedPrefixSites,seedWhereSites]
  let bs := [seedCallBytes,seedBodyBytes]
  let packet := record seedFile 10 t ls
  have read : ReportTapeReads cut 10 writtenSeedReport :=
    (report_bytes_do_not_read_the_link_field t a 10 writtenSeedReport).mpr real.bytes
  refine ⟨t,p,st,real,read,?_⟩
  change checkJointViews seedFile 10 cut ls bs packet (bs.map (bytesView t)) = false
  cases h : checkJointViews seedFile 10 cut ls bs packet (bs.map (bytesView t)) with
  | false => rfl
  | true =>
    have e := common_verified_piece_preserves_fiber (record_passes seedFile 10 t ls)
      (Bool.and_eq_true_iff.mp h).1
      (ds := seedWhereSites) (List.mem_cons_of_mem _ List.mem_cons_self)
      (p := (6,.whereBinder)) (List.mem_cons_of_mem _ List.mem_cons_self)
    have contains : a ∈ cut.links := by
      apply target_in_lexical_fiber_iff.mp
      change 6 ∈ linksTo cut 6 .whereBinder
      change linksTo t 6 .whereBinder = linksTo cut 6 .whereBinder at e
      rw [←e,binder]
      exact List.mem_cons_self
    exact False.elim ((of_decide_eq_true (List.mem_filter.mp contains).2) rfl)

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
