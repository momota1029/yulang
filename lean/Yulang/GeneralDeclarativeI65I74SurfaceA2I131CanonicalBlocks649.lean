import Yulang.GeneralDeclarativeI65I74SurfaceA2I131SeparatorCount649
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131WhereFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

private theorem rec_line649 (r : I121.Rec) (lex : r.lexical = true) :
    r.emit.toList ≠ [] ∧ '\n' ∉ r.emit.toList := by
  rcases r with ⟨n,p,t,f,c,x⟩
  have ⟨hn,hp,ht,hf,hc,hx⟩ :
      identifier n = true ∧ identifier p = true ∧ identifier t = true ∧
      identifier f = true ∧ identifier c = true ∧ identifier x = true := by
    simpa [I121.Rec.lexical,names,and_assoc] using lex
  constructor
  · simp [I121.Rec.emit,I121.Rec.prefix,String.toList_append]
  · unfold I121.Rec.emit I121.Rec.prefix
    dsimp only
    avoidChar623

def RoleBlocks649 (f : Source2) : List String :=
  f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]

theorem role_canonical_penalties649 {bytes : ByteArray} {q : Nat} {f : Source2}
    (can : CanonicalMulti bytes q f) :
    ∀ s ∈ RoleBlocks649 f, blockPenalty649 s.toList = 0 := by
  obtain ⟨_,_,rows,rec,producer,consumer,_⟩ := can
  intro s mem
  simp only [RoleBlocks649,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with hdr|rfl|rfl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hdr
    rw [row_spells_trial_lines632 r]
    exact penalty_zero_of_clean_lines649 _ (trial_row_lines_ne632 _) (trial_row_lines_clean632 _ (List.all_eq_true.mp rows _ hr))
  · have hl : CleanLines623 [f.recursion.emit] := by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact rec_line649 _ rec
    simpa only [String.intercalate_singleton] using penalty_zero_of_clean_lines649 _ (by simp) hl
  · have hl : CleanLines623 [f.producer.emit,f.consumer.emit] := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact call_clean_line623 _ producer
      · exact clean_call2_line632 _ consumer
    simpa only [String.intercalate_cons_cons,String.intercalate_singleton,String.append_assoc] using
      penalty_zero_of_clean_lines649 _ (by simp) hl

/-- Unlike the previous conditional lemma, neither side supplies
cleanliness for the actual projected blocks. Canonical syntax and
the frozen emitted-byte/occurrence equality force that fact. -/
theorem role_partition_from_authored649 {p : PackedEntry} {f : Source2}
    (can : CanonicalMulti p.emit.toUTF8 p.blocks.length f) :
    RolePartition648 p f := by
  have nr : RoleBlocks649 f ≠ [] := by simp [RoleBlocks649]
  have len : (p.blocks.map PackedBlock.text).length = (RoleBlocks649 f).length := by
    simpa [RoleBlocks649,Source2.consumerRow,Source2.recRow] using can.2.1
  have nl : p.blocks.map PackedBlock.text ≠ [] := by
    intro eq
    rw [eq] at len
    exact nr (List.eq_nil_of_length_eq_zero len.symm)
  exact partition_by_separator_budget649 _ _ nl nr len (role_canonical_penalties649 can) can.1

private theorem nonempty_line_syntax649 (pref : String) (rest : String)
    (hp : pref.toList ≠ []) : (pref ++ rest).toList ≠ [] := by
  intro q
  exact hp (List.append_eq_nil_iff.mp (by simpa only [String.toList_append] using q)).1

private theorem body_no_lf649 (x : String) (ok : literalOK x) : '\n' ∉ (Body.string x).emit.toList := by
  have h := ok.2.2
  simp only [Body.emit]
  avoidChar623

private theorem companion_lines649 (c : CompanionLit) (lex : c.Lex) :
    CleanLines623 [c.header,c.methodPrefix ++ c.method ++ c.memberSuffix] := by
  obtain ⟨ho,hl,he,hr,hm,ha,hb⟩ := lex
  have clean := body_no_lf649 c.body hb
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · unfold CompanionLit.header
    constructor
    · simp [String.toList_append]
    · avoidChar623
  · unfold CompanionLit.methodPrefix CompanionLit.memberSuffix
    constructor
    · simp [String.toList_append]
    · avoidChar623

private theorem upper_receiver_clean649 (u : UpperForm) (lex : u.Lex) : '\n' ∉ u.receiver.toList := by
  cases u with
  | field f =>
    obtain ⟨hn,hb,hl,_⟩ := lex
    have clean := body_no_lf649 f.body hl
    simp only [UpperForm.receiver,FieldLit.emit]
    avoidChar623
  | companion d v =>
    obtain ⟨hv,ho,hl,he,ht⟩ := lex
    simp only [UpperForm.receiver,NomLit.emit]
    avoidChar623

private theorem upper_call_clean649 (d : UpperDoc) (lex : d.Lex) :
    d.callLine.toList ≠ [] ∧ '\n' ∉ d.callLine.toList := by
  obtain ⟨hb,hr,ha,hf⟩ := lex
  have receiverClean := upper_receiver_clean649 d.form hf
  have syn : (names [(temporaryCall645 d).name,(temporaryCall645 d).method] &&
      (temporaryCall645 d).first.lex && (temporaryCall645 d).second.lex) = true := by
    have temp : preludeOnlyReceiver.lex = true := by decide
    simp [temporaryCall645,names,hb,hr,ha,temp]
  have rest : '\n' ∉ d.ordinary.emit.toList := by
    have line := (clean_call2_line632 _ syn).2
    simp only [temporaryCall645,Call2.emit,String.toList_append,List.mem_append,not_or] at line
    exact line.1.2
  unfold UpperDoc.callLine UpperDoc.callMiddle UpperDoc.callPrefix
  constructor
  · simp [String.toList_append]
  · avoidChar623

def UpperExtraBlocks649 : UpperForm → List String
  | .field _ => []
  | .companion c _ => [c.emit]

def UpperBlocks649 (d : UpperDoc) (f : Source2) : List String :=
  UpperExtraBlocks649 d.form ++ f.rows.map Row2.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine]

theorem upper_emission_blocks649 {d : UpperDoc} {f : Source2} (lex : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    d.emit = String.intercalate "\n\n" (UpperBlocks649 d f) ++ "\n" := by
  have e := (authored_prelude_layout645 lex can).1
  let prefixRows := f.rows.map Row2.emit ++ [f.recursion.emit]
  have nonempty : prefixRows ≠ [] := by simp [prefixRows]
  have split (x : String) : String.intercalate "\n\n" (prefixRows ++ [x]) =
      String.intercalate "\n\n" prefixRows ++ "\n\n" ++ x := by
    rw [String.intercalate_append_of_ne_nil nonempty (List.cons_ne_nil _ _)]
    simp [String.append_assoc]
  have layout : String.intercalate "\n\n" (f.rows.map Row2.emit ++
      [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine]) =
      producerPrefix645 f ++ "\n" ++ d.callLine := by
    rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine] =
      prefixRows ++ [f.producer.emit ++ "\n" ++ d.callLine] by simp [prefixRows,List.append_assoc]]
    rw [split]
    unfold producerPrefix645
    rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit] =
      prefixRows ++ [f.producer.emit] by simp [prefixRows,List.append_assoc]]
    rw [split]
    simp only [String.append_assoc]
  unfold UpperDoc.emit UpperDoc.callSitePrefix UpperBlocks649
  rw [e]
  cases h : d.form with
  | field a => simpa [UpperForm.extra,UpperExtraBlocks649,prefixRows,List.append_assoc,String.append_assoc] using congrArg (· ++ "\n") layout.symm
  | companion c a =>
    simp only [UpperForm.extra,UpperExtraBlocks649,List.cons_append,
      String.append_assoc]
    rw [String.intercalate_cons_of_ne_nil (by simp)]
    have hl : String.intercalate "\n\n" (f.rows.map Row2.emit ++
        [f.recursion.emit,f.producer.emit ++ "\n" ++ d.callLine]) =
        producerPrefix645 f ++ "\n" ++ d.callLine := by
      simpa [prefixRows,List.append_assoc] using layout
    simp only [List.nil_append]
    rw [show String.intercalate "\n\n" (f.rows.map Row2.emit ++ [f.recursion.emit, f.producer.emit ++ ("\n" ++ d.callLine)]) = producerPrefix645 f ++ "\n" ++ d.callLine by simpa [String.append_assoc] using hl]
    simp [String.append_assoc]

theorem upper_block_penalties649 {d : UpperDoc} {f : Source2} (lex : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    ∀ s ∈ UpperBlocks649 d f, blockPenalty649 s.toList = 0 := by
  intro s mem
  simp only [UpperBlocks649,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (extra|row)|rfl|rfl
  · cases h : d.form with
    | field a => simp [h,UpperExtraBlocks649] at extra
    | companion c a =>
      have hcPair : c.Lex ∧ a.Lex := by simpa [h,UpperForm.Lex] using lex.2.2.2
      have hc := hcPair.1
      obtain rfl : s = c.emit := by simpa [h,UpperExtraBlocks649] using extra
      simpa only [CompanionLit.emit,String.intercalate_cons_cons,String.intercalate_singleton,
        String.append_assoc] using
        penalty_zero_of_clean_lines649 _ (by simp) (companion_lines649 c hc)
  · exact role_canonical_penalties649 can _ (List.mem_append_left _ row)
  · exact role_canonical_penalties649 can _ (List.mem_append_right _ (by simp))
  · have lines : CleanLines623 [f.producer.emit,d.callLine] := by
      intro a mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact call_clean_line623 _ can.2.2.2.2.1
      · exact upper_call_clean649 _ lex
    simpa only [String.intercalate_cons_cons,String.intercalate_singleton,String.append_assoc] using
      penalty_zero_of_clean_lines649 _ (by simp) lines

theorem upper_partition_from_authored649 {p : PackedEntry} {d : UpperDoc} {f : Source2}
    (lex : d.Lex) (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    (bytes : p.emit.toUTF8 = d.emit.toUTF8) (q : p.blocks.length = f.consumerRow + d.form.rowShift) :
    p.blocks.map PackedBlock.text = UpperBlocks649 d f := by
  have shift : (UpperExtraBlocks649 d.form).length = d.form.rowShift := by
    cases d.form <;> simp [UpperExtraBlocks649,UpperForm.rowShift]
  have nr : UpperBlocks649 d f ≠ [] := by simp [UpperBlocks649]
  have len : (p.blocks.map PackedBlock.text).length = (UpperBlocks649 d f).length := by
    simpa [UpperBlocks649,Source2.consumerRow,Source2.recRow,shift,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using q
  have nl : p.blocks.map PackedBlock.text ≠ [] := by
    intro eq
    rw [eq] at len
    exact nr (List.eq_nil_of_length_eq_zero len.symm)
  apply partition_by_separator_budget649 _ _ nl nr len (upper_block_penalties649 lex can)
  rw [← upper_emission_blocks649 lex can]
  exact bytes

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
