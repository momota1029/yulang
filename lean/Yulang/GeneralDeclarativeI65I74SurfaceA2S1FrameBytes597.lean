import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameRaw597

/-! Exact byte ownership of framed documents, even before or outside the
Yulang grammar. Keeping raw bytes rather than just ranges makes the tape
injective in the original byte payload. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

theorem interleaved_text_cons (w : Chars) (ws : List Chars) :
    String.ofList (interleaveLf (w::ws)) =
      String.ofList w ++ (if ws = [] then "\n" else "\n\n" ++ String.ofList (interleaveLf ws)) := by
  cases ws <;> simp [interleaveLf,String.ofList_append]
  rw [←String.append_assoc]
  rfl

theorem placed_raw_sequence (start : Nat) (ws : List String) :
    (placeFrames start ws).map Frame.raw = ws := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [placeFrames,ih]

def reconstructFramedBytes (tape : List Frame) : ByteArray :=
  (String.ofList (interleaveLf (tape.map (fun f => f.raw.toList)))).toByteArray

theorem frameOriginal_payload_reconstruction {b : ByteArray} {tape : List Frame}
    (h : frameOriginal b = some tape) : reconstructFramedBytes tape = b := by
  obtain ⟨ws,_,form,rfl⟩ := (frameOriginal_iff_written_framing _ _).mp h
  rw [form]
  unfold reconstructFramedBytes
  have eq : (placeFrames 0 (ws.map String.ofList)).map (fun f => f.raw.toList) = ws := by
    calc
      _ = ((placeFrames 0 (ws.map String.ofList)).map Frame.raw).map String.toList := by
        simp [List.map_map,Function.comp_def]
      _ = ws := by simp [placed_raw_sequence,List.map_map,Function.comp_def]
  rw [eq]

theorem same_original_owner_tape_forces_same_source_bytes {a b : ByteArray}
    {tape : List Frame} (ha : frameOriginal a = some tape) (hb : frameOriginal b = some tape) :
    a = b :=
  (frameOriginal_payload_reconstruction ha).symm.trans (frameOriginal_payload_reconstruction hb)

theorem raw_frame_factor {ws : List Chars} {i : Nat} {f : Frame} (pre : String)
    (atOwner : (placeFrames pre.utf8ByteSize (ws.map String.ofList))[i]? = some f) :
    ∃ l r, pre ++ String.ofList (interleaveLf ws) = (l ++ f.raw) ++ r ∧
      l.utf8ByteSize = f.span.startByte ∧ f.span.endByte = f.span.startByte + f.raw.utf8ByteSize := by
  induction ws generalizing pre i with
  | nil => simp [placeFrames] at atOwner
  | cons w ws ih =>
    cases i with
    | zero =>
      have eq : f = ⟨⟨pre.utf8ByteSize,pre.utf8ByteSize+(String.ofList w).utf8ByteSize⟩,String.ofList w⟩ := by
        simpa [placeFrames,eq_comm] using atOwner
      rw [eq]
      refine ⟨pre,(if ws=[] then "\n" else "\n\n" ++ String.ofList (interleaveLf ws)),?_,rfl,rfl⟩
      rw [interleaved_text_cons,String.append_assoc]
    | succ i =>
      have step : (placeFrames (pre.utf8ByteSize+(String.ofList w).utf8ByteSize+2)
          (ws.map String.ofList))[i]? = some f := by simpa [placeFrames] using atOwner
      have nonempty : ws ≠ [] := by rintro rfl; simp [placeFrames] at step
      let next := pre ++ String.ofList w ++ "\n\n"
      have two : "\n\n".utf8ByteSize = 2 := rfl
      have span : next.utf8ByteSize = pre.utf8ByteSize+(String.ofList w).utf8ByteSize+2 := by
        simp [next,String.utf8ByteSize_append,two]
      obtain ⟨l,r,h,a,b⟩ := ih next (by rwa [span])
      refine ⟨l,r,?_,a,b⟩
      rw [interleaved_text_cons]
      simp only [nonempty,ite_false]
      simpa [next,String.append_assoc] using h

theorem frameOriginal_reads_its_original_byte_interval {b : ByteArray} {tape : List Frame}
    {i : Nat} {f : Frame} (h : frameOriginal b = some tape) (loc : tape[i]? = some f) :
    b.extract f.span.startByte f.span.endByte = f.raw.toByteArray := by
  obtain ⟨ws,_,rfl,rfl⟩ := (frameOriginal_iff_written_framing _ _).mp h
  obtain ⟨l,r,form,st,en⟩ := raw_frame_factor "" (by simpa using loc)
  simp only [String.empty_append] at form
  rw [form,en,←st]
  exact extract_token l f.raw r

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
