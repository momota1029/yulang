import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialSourceRows632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiTokens631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 8500
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

/-- Compose the exact frame, actual role-name pass and actual row reader
in the isolated implementation. The last comparison keeps the original
exact UTF-8 bytes; no normalized or substitute body is accepted here. -/
theorem decode_trial_frame_exact632 (f : Source2) (bytes : ByteArray)
    (body calls : String) (blocks : List String) (known : List String)
    (utf : String.fromUTF8? bytes = some f.emit)
    (frame : unframe f.emit "" "\n" = some body)
    (sep : splitAll body "\n\n" = blocks)
    (rev : blocks.reverse = calls :: f.recursion.emit :: (f.rows.map Row2.emit).reverse)
    (callsRead : splitAll calls "\n" = [f.producer.emit,f.consumer.emit])
    (prev : parseCall f.producer.emit = some (.call f.producer))
    (namesRead : ((f.rows.map Row2.emit).filter declaresMulti).mapM readMultiNameFixed = some known)
    (rowsRead : (f.rows.map Row2.emit).mapM (fixedTrialRowReader632 known) = some f.rows)
    (recurRead : I121.parseRec f.recursion.emit = some f.recursion)
    (callRead : parseCall2 f.consumer.emit = some f.consumer) :
    decodeTrial bytes = some f := by
  simp only [decodeTrial,utf,Option.bind_eq_bind,Option.bind_some,frame,sep,rev,callsRead,prev,
    List.reverse_reverse]
  change (do
    let ns ← ((f.rows.map Row2.emit).filter declaresMulti).mapM readMultiNameFixed
    let rows ← (f.rows.map Row2.emit).mapM (fixedTrialRowReader632 ns)
    let rec2 ← I121.parseRec f.recursion.emit
    let co ← parseCall2 f.consumer.emit
    let src : Source2 := ⟨rows,rec2,f.producer,co⟩
    if src.emit == f.emit then some src else none) = some f
  simp only [Option.bind_eq_bind,Option.bind_some,namesRead,rowsRead,recurRead,callRead]
  cases f
  simp

private theorem rec_line_exact632 : ∀ (a : I121.Rec), a.lexical = true →
    a.emit.toList ≠ [] ∧ '\n' ∉ a.emit.toList := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "rec_line627"

private theorem caller_parse632 (c : Call2)
    (h : (names [c.name,c.method] && c.first.lex && c.second.lex) = true) :
    parseCall2 c.emit = some c := by
  have ⟨⟨⟨hn,hm⟩,ha⟩,hb⟩ :
      ((identifier c.name = true ∧ identifier c.method = true) ∧ c.first.lex = true) ∧
        c.second.lex = true := by simpa [names] using h
  exact parseCall2_written c hn hm ha hb

private theorem file_call_lines_clean632 (f : Source2)
    (hp : (Row.call f.producer).lexical = true)
    (hc : (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex && f.consumer.second.lex) = true) :
    CleanLines623 [f.producer.emit,f.consumer.emit] := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact call_clean_line623 f.producer hp
  · exact clean_call2_line632 f.consumer hc

/-- Exact byte-level round trip for the canonical written grammar with the
lexically nonempty head and ordinary where-input lists; no report, wire,
K2 receipt, release, or parser-success hypothesis is supplied. -/
theorem decode_trial_canonical_exact632 {bytes : ByteArray} {q : Nat} {f : Source2}
    (can : CanonicalMulti bytes q f) (ready : ∀ row ∈ f.rows,TrialRowReady632 row) :
    decodeTrial bytes = some f := by
  obtain ⟨original,_,lex,rec,pr,co,partition⟩ := can
  let callLines := [f.producer.emit,f.consumer.emit]
  let calls := f.producer.emit ++ "\n" ++ f.consumer.emit
  let blocks := f.rows.map Row2.emit ++ [f.recursion.emit,calls]
  let body := String.intercalate "\n\n" blocks
  have cc : CleanLines623 callLines := file_call_lines_clean632 f pr co
  have rc : CleanLines623 [f.recursion.emit] := by
    intro s hh
    obtain rfl := List.mem_singleton.mp hh
    exact rec_line_exact632 _ rec
  have readC : splitAll calls "\n" = callLines := by
    have hh := split_lf_lines623 callLines (by simp [callLines]) cc
    simpa only [calls,callLines,String.intercalate_cons_cons,String.intercalate_singleton,
      String.append_assoc] using hh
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
  have utf : String.fromUTF8? bytes = some f.emit := by
    rw [original]
    exact S1.string_from_its_own_bytes _
  have frame : unframe f.emit "" "\n" = some body := trailing_lf_frames622 _
  have ts : splitAll body "\n\n" = blocks := split_all_good_blocks622 _ bs clean
  have rev : blocks.reverse = calls :: f.recursion.emit :: (f.rows.map Row2.emit).reverse := by
    simp only [blocks,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  exact decode_trial_frame_exact632 f bytes body calls blocks (trialKnownRoleNames632 f)
    utf frame ts rev readC (call_emit_roundtrip623 _ pr) (exact_binary_role_names632 _ lex)
    (trial_rows_exact632 f lex partition ready) (I121.rec_emit_is_parsed _ rec) (caller_parse632 _ co)

/-- The independent frozen raw premise supplies the syntactic readiness
as a consequence. This establishes the original-file *ingress* for the
isolated repair and does not claim a checker soundness or select a new
certified statement. -/
theorem decode_trial_exact_for_raw632 {bytes : ByteArray} {q : Nat} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (auth : RawMulti f p x l r) :
    decodeTrial bytes = some f :=
  decode_trial_canonical_exact632 can (raw_implies_trial_row_ready632 can auth)

theorem same_original_raw_source_unique632 {bytes : ByteArray} {q1 q2 : Nat} {f g : Source2}
    {p1 p2 : ProjectionAt} {x1 x2 : RawProducer} {l1 r1 l2 r2 : Shape}
    (c1 : CanonicalMulti bytes q1 f) (c2 : CanonicalMulti bytes q2 g)
    (a1 : RawMulti f p1 x1 l1 r1) (a2 : RawMulti g p2 x2 l2 r2) : f = g :=
  Option.some.inj ((decode_trial_exact_for_raw632 c1 a1).symm.trans (decode_trial_exact_for_raw632 c2 a2))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
