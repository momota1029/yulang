import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameExact597

/-! Exact declarative meaning of the framing algorithm for arbitrary
validly framed UTF-8, independently of any Yulang grammar. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597


def Frameable (ws : List Chars) : Prop := ∀ w ∈ ws, Interior w ∧ w ≠ []

theorem enough_room_for_frames (ws : List Chars) (valid : Frameable ws) :
    ws.length+1 ≤ (interleaveLf ws).length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have len : 0 < w.length := by
      cases k : w with
      | nil => exact False.elim ((valid w (by simp)).2 k)
      | cons => simp
    cases ws with
    | nil =>
      simp only [interleaveLf,List.length_append,List.length_cons,List.length_nil]
      omega
    | cons z zs =>
      have more := ih (fun w mem => valid w (List.mem_cons_of_mem _ mem))
      simp only [interleaveLf,List.length_append,List.length_cons] at *
      omega

theorem interleaved_nonempty_has_more_than_one_char {w : Chars} {ws}
    (valid : Frameable (w::ws)) : interleaveLf (w::ws) ≠ ['\n'] := by
  intro e
  have h := enough_room_for_frames _ valid
  rw [e] at h
  simp at h

theorem scanFrames_reads_all_interleaved {ws : List Chars} (valid : Frameable ws)
    (has : ws ≠ []) {fuel : Nat} (room : ws.length ≤ fuel) :
    scanFrames fuel (interleaveLf ws) = some ws := by
  induction ws generalizing fuel with
  | nil => contradiction
  | cons w ws ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨safe,ne⟩ := valid w (by simp)
      cases ws with
      | nil =>
        change scanFrames (fuel+1) (w ++ Delimiter.eof.spelling) = _
        rw [scanFrames,takeFrame_owned safe]
        simp [ne]
      | cons z zs =>
        have count : (z::zs).length ≤ fuel := by simpa using room
        have next := ih (fun w mem => valid w (List.mem_cons_of_mem _ mem)) (by simp) count
        change scanFrames (fuel+1) (w ++ (Delimiter.more (interleaveLf (z::zs))).spelling) = _
        rw [scanFrames,takeFrame_owned safe]
        simp [ne,next]

theorem frameStrings_reads_the_exact_interleaved_source {ws : List Chars} (valid : Frameable ws) :
    frameStrings (String.ofList (interleaveLf ws)) = some (ws.map String.ofList) := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    have count := enough_room_for_frames _ valid
    have k := scanFrames_reads_all_interleaved valid (by simp) (fuel := (interleaveLf (w::ws)).length+1) (by omega)
    simp [frameStrings,interleaved_nonempty_has_more_than_one_char valid,k]

theorem frameStrings_recovers_exact_partition {s : String} {words : List String}
    (hit : frameStrings s = some words) :
    ∃ ws, Frameable ws ∧ s.toList = interleaveLf ws ∧ words = ws.map String.ofList := by
  unfold frameStrings at hit
  split at hit
  · rename_i first
    have h := Option.some.inj hit
    subst words
    exact ⟨[],fun _ m => False.elim (List.not_mem_nil m),first,rfl⟩
  · cases good : scanFrames (s.toList.length+1) s.toList with
    | none => simp [good] at hit
    | some ws =>
      obtain ⟨same,inside⟩ := scanFrames_partitions_actual_source good
      exact ⟨ws,inside,same,by simpa [good] using hit.symm⟩

/-- Independent relation on the original byte payload and proposed tape.
It contains no File, syntax parser result, or shared printer. -/
def WrittenFraming (b : ByteArray) (tape : List Frame) : Prop :=
  ∃ ws, Frameable ws ∧ b = (String.ofList (interleaveLf ws)).toByteArray ∧
    tape = placeFrames 0 (ws.map String.ofList)

theorem frameOriginal_iff_written_framing (b : ByteArray) (tape : List Frame) :
    frameOriginal b = some tape ↔ WrittenFraming b tape := by
  constructor
  · intro hit
    unfold frameOriginal at hit
    cases decode : String.fromUTF8? b with
    | none => simp [decode] at hit
    | some s =>
      have bytes : b = s.toByteArray := by
        unfold String.fromUTF8? at decode
        split at decode
        · exact congrArg String.toByteArray (Option.some.inj decode)
        · contradiction
      cases got : frameStrings s with
      | none => simp [decode,got] at hit
      | some words =>
        have eq : placeFrames 0 words = tape := by simpa [decode,got] using hit
        obtain ⟨ws,valid,original,parts⟩ := frameStrings_recovers_exact_partition got
        refine ⟨ws,valid,?_,eq.symm.trans (congrArg (placeFrames 0) parts)⟩
        rw [bytes,←original,String.ofList_toList]
  · rintro ⟨ws,valid,rfl,rfl⟩
    unfold frameOriginal
    rw [string_from_its_own_bytes]
    change (do let words ← frameStrings (String.ofList (interleaveLf ws)); pure (placeFrames 0 words)) = _
    rw [frameStrings_reads_the_exact_interleaved_source valid]
    rfl

theorem written_framing_is_unique {b : ByteArray} {x y : List Frame}
    (a : WrittenFraming b x) (c : WrittenFraming b y) : x = y :=
  Option.some.inj (((frameOriginal_iff_written_framing _ _).mpr a).symm.trans ((frameOriginal_iff_written_framing _ _).mpr c))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
