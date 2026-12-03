import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameLex597
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileSegments596

/-! On the unchanged canonical scope, the independent physical frame tape
is complete, ordered, and exactly agrees with the source owners. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Span)
open File596

theorem statement_chars_nonempty (s : Stmt) : s.spell.toList ≠ [] := by
  cases s <;> simp [Stmt.spell,implLead,String.toList_append]

theorem scanFrames_on_document {ss : List Stmt} (nonempty : ss ≠ [])
    (good : ∀ s ∈ ss, Clean s.spell) {fuel : Nat} (room : ss.length ≤ fuel) :
    scanFrames fuel (document ss).toList = some (ss.map (fun s => s.spell.toList)) := by
  induction ss generalizing fuel with
  | nil => contradiction
  | cons s ss ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have well : Interior s.spell.toList := good s (by simp)
      have non : s.spell ≠ "" := fun eq => statement_chars_nonempty s (by simp [eq])
      cases ss with
      | nil =>
        have form : (document [s]).toList = s.spell.toList ++ Delimiter.eof.spelling := by
          rw [document_first]
          simp [Delimiter.spelling,String.toList_append]
        rw [form,scanFrames,takeFrame_owned well]
        simp [non]
      | cons t ts =>
        let stop : Delimiter := .more ((document (t::ts)).toList)
        have form : (document (s::t::ts)).toList = s.spell.toList ++ stop.spelling := by
          rw [document_first]
          simp [Delimiter.spelling,stop,String.toList_append]
        have next := ih (by simp) (fun w mem => good w (List.mem_cons_of_mem _ mem))
          (show (t::ts).length ≤ fuel by simpa using room)
        rw [form,scanFrames,takeFrame_owned well]
        simp [non,stop,next]

theorem frameStrings_on_document (ss : List Stmt) (good : ∀ s ∈ ss, Clean s.spell) :
    frameStrings (document ss) = some (ss.map Stmt.spell) := by
  cases ss with
  | nil => rfl
  | cons s rest =>
    have notblank := document_cons_is_not_empty_document s rest
    have enough : (s::rest).length ≤ (document (s::rest)).toList.length+1 := by
      have h := document_has_enough_characters (s::rest)
      omega
    have h := scanFrames_on_document (by simp) good enough
    simp [frameStrings,notblank,h,List.map_map,Function.comp_def]

def rowFrames (rs : List (Located Stmt)) : List Frame :=
  rs.map fun r => ⟨r.span,r.value.spell⟩

theorem frames_from_located_spelling (start : Nat) (ss : List Stmt) :
    placeFrames start (ss.map Stmt.spell) = rowFrames (makeRows start ss) := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih =>
    simp [rowFrames,placeFrames,makeRows,ih]

theorem original_frames_match_all_authored_owners {b : ByteArray} {f : File}
    (actual : AuthoredFile b f) :
    frameOriginal b = some (rowFrames f.rows) := by
  obtain ⟨rfl,scope,_⟩ := actual
  have words : ∀ s ∈ f.rows.map Located.value, Clean s.spell := by
    intro s mem
    obtain ⟨row,seen,eq⟩ := List.mem_map.mp mem
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp seen
    rw [←eq]
    exact all_scoped_original_statement_interiors scope atRow
  have positions := canonical_row_positions scope
  have sameText : f.text = document (f.rows.map Located.value) := by
    unfold SyntaxScope scopeCheck rowsRead at scope
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at scope
    exact scope.1.1
  unfold frameOriginal
  rw [string_from_its_own_bytes]
  change (do
    let chunks ← frameStrings f.text
    pure (placeFrames 0 chunks)) = _
  rw [sameText,frameStrings_on_document _ words]
  change some (placeFrames 0 ((f.rows.map Located.value).map Stmt.spell)) = _
  rw [frames_from_located_spelling,← positions]

theorem decoder_and_independent_frames_agree {b : ByteArray} {f : File}
    (d : decodeOriginalAssociatedFile b = some f) :
    frameOriginal b = some (rowFrames f.rows) :=
  original_frames_match_all_authored_owners (authoredAssociatedDecoderSound d)

/-- The untrusted input tape can demand a particular physical split, but
cannot provide syntax, influence decoding, or replace a whole-file check. -/
def verifyOwnerFrames (b : ByteArray) (supplied : List Frame) : Option File := do
  let got ← frameOriginal b
  if got = supplied then decodeOriginalAssociatedFile b else none

theorem verifyOwnerFrames_iff_original_owners {b : ByteArray} {supplied : List Frame} {f : File} :
    verifyOwnerFrames b supplied = some f ↔ AuthoredFile b f ∧ supplied = rowFrames f.rows := by
  constructor
  · intro accept
    unfold verifyOwnerFrames at accept
    cases h : frameOriginal b with
    | none => simp [h] at accept
    | some got =>
      simp only [h,Option.bind_eq_bind,Option.bind_some] at accept
      split at accept
      · rename_i same
        have authentic := authoredAssociatedDecoderSound accept
        have known := Option.some.inj (h.symm.trans (original_frames_match_all_authored_owners authentic))
        exact ⟨authentic,same.symm.trans known⟩
      · contradiction
  · rintro ⟨authentic,rfl⟩
    simp [verifyOwnerFrames,original_frames_match_all_authored_owners authentic,authoredAssociatedDecoderComplete authentic]

theorem certified_owner_frame_has_its_exact_original_bytes {b : ByteArray} {f : File}
    {r : Located Stmt} {i : Nat} {supplied : List Frame}
    (a : verifyOwnerFrames b supplied = some f) (src : f.rows[i]? = some r) :
    supplied[i]? = some ⟨r.span,r.value.spell⟩ ∧
    b.extract r.span.startByte r.span.endByte = r.value.spell.toByteArray := by
  obtain ⟨auth,rfl⟩ := verifyOwnerFrames_iff_original_owners.mp a
  exact ⟨by simp [rowFrames,src],auth.2.2 i r src⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
