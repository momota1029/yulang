import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairFileSound633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairGuards633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem rec_line_clean633 : ∀ (r : I121.Rec), r.lexical = true →
    r.emit.toList ≠ [] ∧ '\n' ∉ r.emit.toList := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "rec_line627"

private theorem call_lines_clean633 : ∀ (f : Source2),
    (Row.call f.producer).lexical = true →
    (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex && f.consumer.second.lex) = true →
    CleanLines623 [f.producer.emit,f.consumer.emit] := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124TrialFileIngress632" "file_call_lines_clean632"

private theorem exact_emitted_frame633 (f : Source2) (lex : f.rows.all Row2.lex = true)
    (recLex : f.recursion.lexical = true) (producerLex : (Row.call f.producer).lexical = true)
    (consumerLex : (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex &&
      f.consumer.second.lex) = true) :
    let calls := f.producer.emit ++ "\n" ++ f.consumer.emit
    let blocks := f.rows.map Row2.emit ++ [f.recursion.emit,calls]
    let body := String.intercalate "\n\n" blocks
    unframe f.emit "" "\n" = some body ∧
      (splitAll body "\n\n").reverse = calls :: f.recursion.emit :: (f.rows.map Row2.emit).reverse := by
  let callLines := [f.producer.emit,f.consumer.emit]
  let calls := f.producer.emit ++ "\n" ++ f.consumer.emit
  let blocks := f.rows.map Row2.emit ++ [f.recursion.emit,calls]
  let body := String.intercalate "\n\n" blocks
  change unframe f.emit "" "\n" = some body ∧ _
  have cc := call_lines_clean633 f producerLex consumerLex
  have rc : CleanLines623 [f.recursion.emit] := by
    intro s hh
    obtain rfl := List.mem_singleton.mp hh
    exact rec_line_clean633 _ recLex
  have clean : ∀ s ∈ blocks,CleanBlock622 s.toList := by
    intro s seen
    simp only [blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with row | rfl | rfl
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp row
      exact trial_row_block_clean632 x (List.all_eq_true.mp lex x hx)
    · have hh := cleanBlock_of_lines623 [f.recursion.emit] rc
      rw [String.intercalate_singleton] at hh
      exact hh
    · have hh := cleanBlock_of_lines623 callLines cc
      simpa only [calls,callLines,String.intercalate_cons_cons,String.intercalate_singleton,
        String.append_assoc] using hh
  have bs : blocks ≠ [] := by
    intro no
    have bad := (List.append_eq_nil_iff.mp no).2
    contradiction
  have ts : splitAll body "\n\n" = blocks := split_all_good_blocks622 _ bs clean
  refine ⟨trailing_lf_frames622 _,?_⟩
  change (splitAll body "\n\n").reverse = calls :: f.recursion.emit :: (f.rows.map Row2.emit).reverse
  rw [ts]
  simp only [blocks,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]

private theorem parsed_own_rows633 {ls : List Row2} {g : String → Option Row2}
    (h : (ls.map Row2.emit).mapM g = some ls) :
    ∀ row ∈ ls,g row.emit = some row := by
  induction ls with
  | nil => simp
  | cons row ls ih =>
    rw [List.map_cons,List.mapM_cons] at h
    obtain ⟨rr,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs,readTail,h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj h)
    intro row' found
    rcases List.mem_cons.mp found with rfl | h
    · exact read
    · exact ih readTail _ h

private theorem parsed_new_role_known633 (known : List String) (d : Impl2)
    (lex : (Row2.impl d).lex = true)
    (h : fixedTrialRowReader632 known (Row2.impl d).emit = some (.impl d)) :
    d.role ∈ known := by
  obtain ⟨head,rest,fr,_⟩ := trial_row_head_shapes632 (.impl d)
  have flags := binary_dispatch_exact632 (.impl d) lex
  rw [fixed_trial_row_reader_steps632,trial_row_split_lines632 _ lex,fr] at h
  simp only [flags,isBinaryRoleRow632,Bool.false_eq_true,ite_false,
    new_impl_dispatch_exact632 d lex] at h
  cases eq : known.contains d.role
  · simp only [eq,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp h
    cases bad
  · exact List.contains_iff_mem.mp eq

private theorem parsed_legacy_role_not_known633 (known : List String) (d : Impl629)
    (lex : (Row2.legacy (.impl d)).lex = true)
    (h : fixedTrialRowReader632 known (Row2.legacy (.impl d)).emit = some (.legacy (.impl d))) :
    d.role ∉ known := by
  obtain ⟨head,rest,fr,_⟩ := trial_row_head_shapes632 (.legacy (.impl d))
  have flags := binary_dispatch_exact632 (.legacy (.impl d)) lex
  rw [fixed_trial_row_reader_steps632,trial_row_split_lines632 _ lex,fr] at h
  simp only [flags,isBinaryRoleRow632,Bool.false_eq_true,ite_false,
    old_impl_dispatch_exact632 d lex] at h
  intro hx
  have eq := List.contains_iff_mem.mpr hx
  simp only [eq,ite_true] at h
  obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp h
  cases bad

/-- The repaired byte reader recovers the full frozen canonical relation,
including the legacy/binary header partition. Neither canonicality nor
lexical readiness was pre-supplied to this reverse direction. -/
theorem decoded_trial_source_is_canonical633 {bytes : ByteArray} {f : Source2}
    (h : decodeTrial bytes = some f) : CanonicalMulti bytes f.consumerRow f := by
  obtain ⟨fr⟩ := actual_trial_frame_recovers633 h
  obtain ⟨lex,lr,lp,lc⟩ := trial_frame_lexical633 fr
  refine ⟨fr.exactBytes,rfl,lex,lr,lp,lc,?_⟩
  obtain ⟨frame,bc⟩ := exact_emitted_frame633 f lex lr lp lc
  have sameBody := Option.some.inj (fr.framed.symm.trans frame)
  have data := fr.blocks
  rw [sameBody,bc] at data
  have revRows := (List.cons.inj (List.cons.inj data).2).2
  have exactRows : fr.rawRows = f.rows.map Row2.emit := by
    have hh := congrArg List.reverse revRows
    simpa using hh.symm
  have n0 := fr.names
  rw [exactRows,exact_binary_role_names632 f.rows lex] at n0
  have nEq : trialKnownRoleNames632 f = fr.known := Option.some.inj n0
  have r0 := fr.rows
  rw [exactRows,← nEq] at r0
  have parsed := parsed_own_rows633 r0
  constructor
  · intro j d row
    have seen := source_row_occurs633 row
    exact (trial_known_names_occurrences632 f d.role).mp
      (parsed_new_role_known633 _ d (List.all_eq_true.mp lex _ seen) (parsed _ seen))
  · intro j d row k r atRole name
    have seen := source_row_occurs633 row
    have no := parsed_legacy_role_not_known633 _ d (List.all_eq_true.mp lex _ seen) (parsed _ seen)
    exact no ((trial_known_names_occurrences632 f _).mpr ⟨k,r,atRole,name⟩)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
