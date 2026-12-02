import Yulang.GeneralDeclarativeI65I74SurfaceAcceptedWhereAlignment591
import Yulang.GeneralDeclarativeI65I74SurfaceWrittenReferenceActual589

/-! Real acceptance applications and a negative boundary: even *all*
selected byte origins, with their original coordinates, do not attest
the candidate roster. A distinct, genuine later declaration can change it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1 S1.S2 S1.S2.S3 S1.S2.S3.Acceptance589 S1.S2.S3.Runner588

theorem actual_accepted_seed_supplies_the_entire_byte_receipt :
    ByteReceipt seedFile 10 writtenSeedReport :=
  original_file_acceptance_implies_authored_byte_receipt actual_seed_with_hand_read_reference_is_accepted

theorem actual_accepted_keep_supplies_the_entire_byte_receipt :
    ByteReceipt captureFile 10 writtenKeepReport :=
  original_file_acceptance_implies_authored_byte_receipt actual_keep_with_hand_read_reference_is_accepted

def addedRival : Impl :=
  ⟨"ShowAtom",.named "seed",none,"show_atom","z","u",⟨⟨525,532⟩,"rival"⟩⟩

def seedWithLaterRival : File :=
  ⟨seedFile.text ++ "impl ShowAtom seed:\n    our z.show_atom u = \"rival\"\n",
    seedFile.statements ++ [⟨⟨481,532⟩,.implementation addedRival⟩]⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem later_rival_is_a_genuine_scoped_source : SyntaxScope seedWithLaterRival := by decide +kernel

theorem later_rival_keeps_the_entire_old_report_byte_receipt :
    ByteReceipt seedWithLaterRival 10 writtenSeedReport := by
  have sc := later_rival_is_a_genuine_scoped_source
  obtain ⟨row,loc,tag,call⟩ :=
    call_at_has_exact_original_tokens sc (show CallAt seedWithLaterRival 10 seedCall from rfl)
  have rootExact : BodyExact seedWithLaterRival 2 writtenSeedReport.rootBody :=
    ⟨seedImpl2,rfl,rfl,rfl⟩
  let childBody : BodyOrigin := ⟨3,0,seedImpl0.rhs⟩
  have childExact : BodyExact seedWithLaterRival 0 childBody := ⟨seedImpl0,rfl,rfl,rfl⟩
  obtain ⟨rootSpan,d,lookup,root⟩ := exact_body_points_to_original_bytes sc rootExact
  obtain ⟨leafSpan,leaf,atLeaf,leafBody⟩ := exact_body_points_to_original_bytes sc childExact
  have e : d = seedImpl2 := (lookup_impl_agrees lookup (show LookupImpl seedWithLaterRival 2 6 seedImpl2 from rfl)).1
  have b : leaf = seedImpl0 := (lookup_impl_agrees atLeaf (show LookupImpl seedWithLaterRival 0 3 seedImpl0 from rfl)).1
  subst d
  subst leaf
  let cl : Located Clause := ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩
  have clBytes := root.2.2.2.1.2.2.2 cl rfl
  exact ⟨row,seedCall,rootSpan,seedImpl2,loc,tag,rfl,call.2.1,call,root,
    cl,leafSpan,seedImpl0,rfl,rfl,rfl,clBytes.1,clBytes.2.1,clBytes.2.2,rfl,leafBody⟩

theorem later_rival_blocks_positive_election (s : Election) :
    ¬ Selects seedWithLaterRival seedCall s := by
  intro el
  change false = true ∧ _ at el
  cases el.1

theorem later_rival_rejects_every_positive_pair_despite_the_old_authored_bytes
    (r : SelectedReport) (w : SurfaceWire) :
    checkOriginalFile588 seedWithLaterRival 10 (.source r) (.source w) = false := by
  cases ok : checkOriginalFile588 seedWithLaterRival 10 (.source r) (.source w) with
  | false => rfl
  | true =>
    obtain ⟨_,c,s,_,_,_,site,_,_,positive,_,_⟩ :=
      (original_file_gate_iff_written_file_reference ..).mp ok
    have same : c = seedCall := by
      have h := Option.some.inj (site.symm.trans
        (show CallAt seedWithLaterRival 10 seedCall from rfl))
      exact Statement.invocation.inj h
    subst c
    exact False.elim (later_rival_blocks_positive_election s positive.1)


theorem genuine_seed_applies_the_entire_accepted_source_and_stage_alignment :
    ∃ c t p stage, CallAt seedFile 10 c ∧ Emit574.emit seedFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some stage ∧
      StageByteCoverage seedFile 10 c p stage ∧ ByteReceipt seedFile 10 writtenSeedReport ∧
      SelectedWhereAlignment seedFile stage writtenSeedReport :=
  original_file_positive_acceptance_agrees_with_actual_stage_bytes
    actual_seed_with_hand_read_reference_is_accepted

theorem genuine_keep_applies_the_entire_accepted_source_and_stage_alignment :
    ∃ c t p stage, CallAt captureFile 10 c ∧ Emit574.emit captureFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some stage ∧
      StageByteCoverage captureFile 10 c p stage ∧ ByteReceipt captureFile 10 writtenKeepReport ∧
      SelectedWhereAlignment captureFile stage writtenKeepReport :=
  original_file_positive_acceptance_agrees_with_actual_stage_bytes
    actual_keep_with_hand_read_reference_is_accepted

theorem even_matching_static_where_and_local_bytes_do_not_authenticate_positive_choice :
    (∃ t p stage, Emit574.emit seedWithLaterRival 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some stage ∧
      StageByteCoverage seedWithLaterRival 10 seedCall p stage ∧
      ByteReceipt seedWithLaterRival 10 writtenSeedReport ∧
      SelectedWhereAlignment seedWithLaterRival stage writtenSeedReport) ∧
    checkOriginalFile588 seedWithLaterRival 10 (.source writtenSeedReport) (.source writtenSeedWire) = false := by
  have sc := later_rival_is_a_genuine_scoped_source
  have ca : CallAt seedWithLaterRival 10 seedCall := rfl
  obtain ⟨t,p,s,em,pr,st,cover⟩ :=
    executable_stage_outputs_byte_backed_raw_and_where_origins seedWithLaterRival 10 seedCall sc ca
  have bytes := later_rival_keeps_the_entire_old_report_byte_receipt
  exact ⟨⟨t,p,s,em,pr,st,cover,bytes,accepted_child_matches_one_static_where_seed sc bytes cover⟩,
    later_rival_rejects_every_positive_pair_despite_the_old_authored_bytes _ _⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
