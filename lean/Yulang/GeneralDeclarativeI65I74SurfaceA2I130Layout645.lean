import Yulang.GeneralDeclarativeI65I74SurfaceA2I130LegacyRows645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

def producerPrefix645 (f : Source2) : String :=
  String.intercalate "\n\n" (f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit])

def temporaryCall645 (d : UpperDoc) : Call2 :=
  ⟨d.binding,preludeOnlyReceiver,d.request,d.ordinary⟩

theorem producer_prefix_peel645 (f : Source2) :
    f.emit = producerPrefix645 f ++ "\n" ++ f.consumer.emit ++ "\n" := by
  let core := f.rows.map Row2.emit ++ [f.recursion.emit]
  have nonempty : core ≠ [] := by simp [core]
  have split (x : String) :
      String.intercalate "\n\n" (core ++ [x]) = String.intercalate "\n\n" core ++ "\n\n" ++ x := by
    rw [String.intercalate_append_of_ne_nil nonempty (List.cons_ne_nil _ _)]
    simp [String.append_assoc]
  change String.intercalate "\n\n" (f.rows.map Row2.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]) ++ "\n" = _
  rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit] =
    core ++ [f.producer.emit ++ "\n" ++ f.consumer.emit] by simp [core,List.append_assoc]]
  rw [split]
  unfold producerPrefix645
  rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit] =
    core ++ [f.producer.emit] by simp [core,List.append_assoc]]
  rw [split]
  simp only [String.append_assoc]

private theorem from_utf645 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  rw [String.toUTF8_eq_toByteArray,String.fromUTF8?,dite_eq_left s.isValidUTF8]
  congr 1

private theorem call_names645 (c : Call2)
    (h : (names [c.name,c.method] && c.first.lex && c.second.lex) = true) :
    identifier c.name = true ∧ identifier c.method = true ∧ c.first.lex = true ∧
      c.second.lex = true := by
  simpa [names,and_assoc] using h

theorem authored_prelude_layout645 {d : UpperDoc} {f : Source2} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    d.prelude = producerPrefix645 f ∧ f.consumer = temporaryCall645 d := by
  have syn : (names [(temporaryCall645 d).name,(temporaryCall645 d).method] &&
      (temporaryCall645 d).first.lex && (temporaryCall645 d).second.lex) = true := by
    have t : preludeOnlyReceiver.lex = true := by decide
    simp [temporaryCall645,names,l.1,l.2.1,l.2.2.1,t]
  have same : d.preludeOnlyText = f.emit := by
    have r := congrArg String.fromUTF8? can.1
    simpa only [from_utf645,Option.some.injEq] using r
  have f1 : finalLine d.preludeOnlyText = some (d.prelude,(temporaryCall645 d).emit) := by
    have h : d.preludeOnlyText = d.prelude ++ "\n" ++ (temporaryCall645 d).emit ++ "\n" := by
      simp [UpperDoc.preludeOnlyText, temporaryCall645, Call2.emit,
        UpperDoc.callPrefix,UpperDoc.callMiddle,String.append_assoc]
    rw [h]
    exact final_line_written _ _ (clean_call2_line632 _ syn).2
  have lex : (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex &&
      f.consumer.second.lex) = true := can.2.2.2.2.2.1
  have f2 : finalLine f.emit = some (producerPrefix645 f,f.consumer.emit) := by
    rw [producer_prefix_peel645]
    exact final_line_written _ _ (clean_call2_line632 _ lex).2
  have eq := Prod.mk.inj (Option.some.inj (f1.symm.trans ((congrArg finalLine same).trans f2)))
  obtain ⟨hn,hm,ha,hb⟩ := call_names645 _ lex
  obtain ⟨sn,sm,sa,sb⟩ := call_names645 _ syn
  refine ⟨eq.1,?_⟩
  have parse := congrArg parseCall2 eq.2
  rw [parseCall2_written _ sn sm sa sb,parseCall2_written _ hn hm ha hb] at parse
  exact (Option.some.inj parse).symm

theorem upper_request_original645 {d : UpperDoc} {f : Source2} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f) :
    f.consumer.method = d.request := by
  exact congrArg Call2.method (authored_prelude_layout645 l can).2

/-- Each intercalated row has its own split and byte length, without any
assumption about distinct strings or ASCII. -/
theorem intercalate_row_splice645 (sep : String) (ss : List String) (j : Nat) (token : String)
    (atRow : ss[j]? = some token) :
    ∃ b a, String.intercalate sep ss = b ++ token ++ a ∧
      b.utf8ByteSize = ((ss.take j).map (fun s => s.utf8ByteSize + sep.utf8ByteSize)).sum := by
  induction ss generalizing j with
  | nil => simp at atRow
  | cons s tail ih =>
    cases j with
    | zero =>
      have h : s = token := Option.some.inj atRow
      subst s
      cases tail with
      | nil => exact ⟨"","",by simp,by simp⟩
      | cons t ts =>
        exact ⟨"",sep ++ String.intercalate sep (t::ts),
          by simp [String.intercalate_cons_cons,String.append_assoc],by simp⟩
    | succ j =>
      have ht : tail[j]? = some token := atRow
      obtain ⟨b,a,he,sz⟩ := ih j ht
      cases tail with
      | nil => simp at ht
      | cons t ts =>
        refine ⟨s ++ sep ++ b,a,?_,?_⟩
        · rw [String.intercalate_cons_cons,he]
          simp only [String.append_assoc]
        · simp [String.utf8ByteSize_append,sz,Nat.add_assoc]

theorem original_decl_splice645 {d : UpperDoc} {f : Source2} (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    {i : Nat} {row : Row2} (atRow : f.rows[i]? = some row) :
    ∃ b a, d.emit = b ++ row.emit ++ a ∧ b.utf8ByteSize = originalRow645 d f i := by
  let tail := [f.recursion.emit,f.producer.emit]
  let blocks := f.rows.map Row2.emit ++ tail
  have bound : i < f.rows.length := (List.getElem?_eq_some_iff.mp atRow).1
  have bmap : i < (f.rows.map Row2.emit).length := by simpa using bound
  have href : blocks[i]? = some row.emit := by
    rw [List.getElem?_append_left bmap,List.getElem?_map,atRow,Option.map_some]
  obtain ⟨p,q,join,sz⟩ := intercalate_row_splice645 "\n\n" blocks i _ href
  refine ⟨d.form.extra ++ p,q ++ "\n" ++ d.callLine ++ "\n",?_,?_⟩
  · unfold UpperDoc.emit UpperDoc.callSitePrefix
    rw [(authored_prelude_layout645 l can).1]
    change ((d.form.extra ++ String.intercalate "\n\n" blocks ++ "\n") ++ d.callLine ++ "\n") = _
    rw [join]
    simp only [String.append_assoc]
  · have ht : i ≤ (f.rows.map Row2.emit).length := Nat.le_of_lt bmap
    have size : p.utf8ByteSize = f.rowAt i := by
      rw [sz]
      dsimp only [blocks]
      rw [List.take_append_of_le_length ht, ← List.map_take, List.map_map]
      rfl
    simp [originalRow645,String.utf8ByteSize_append,size]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
