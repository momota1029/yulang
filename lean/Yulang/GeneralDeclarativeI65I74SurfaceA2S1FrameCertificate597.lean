import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameBoundary597

/-! A direct byte certificate checker: the original source is compared to
reconstructed bytes, not decoded by the lexer. Only the supplied pieces
are examined for the local LF law. This gives a second acceptance path for
owner evidence without any external File or inference packet. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open File596

def interiorPieceCheck (w : Chars) : Bool :=
  decide (w ≠ []) && decide (takeFrame (w ++ Delimiter.eof.spelling) = some (w,.eof))

theorem interiorPieceCheck_iff (w : Chars) :
    interiorPieceCheck w = true ↔ Interior w ∧ w ≠ [] := by
  simp only [interiorPieceCheck,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨fun ⟨ne,h⟩ => ⟨(takeFrame_exact_prefix h).2,ne⟩,
    fun ⟨valid,ne⟩ => ⟨ne,takeFrame_owned valid _⟩⟩

/-- Physical validity without decoding the original bytes or reproducing a
position list from an authored File. All offsets are recomputed from the
UTF-8 widths of the supplied raw pieces; exact bytes bind them to the source. -/
def checkByteCertificate (b : ByteArray) (tape : List Frame) : Bool :=
  decide (tape = placeFrames 0 (tape.map Frame.raw)) &&
    (tape.all fun f => interiorPieceCheck f.raw.toList) &&
    decide (reconstructFramedBytes tape = b)

theorem checkByteCertificate_iff_written_framing (b : ByteArray) (tape : List Frame) :
    checkByteCertificate b tape = true ↔ WrittenFraming b tape := by
  simp only [checkByteCertificate,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨positions,parts⟩,bytes⟩
    let ws := tape.map (fun f => f.raw.toList)
    refine ⟨ws,?_,bytes.symm,?_⟩
    · intro w hit
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hit
      exact (interiorPieceCheck_iff _).mp (parts f mem)
    · have texts : ws.map String.ofList = tape.map Frame.raw := by
        simp [ws,List.map_map,Function.comp_def]
      rwa [texts]
  · intro authentic
    have known := (frameOriginal_iff_written_framing b tape).mpr authentic
    obtain ⟨ws,valid,_,rfl⟩ := authentic
    refine ⟨⟨?_,?_⟩,frameOriginal_payload_reconstruction known⟩
    · rw [placed_raw_sequence]
    · intro f mem
      have good : f.raw ∈ ws.map String.ofList := by
        rw [←placed_raw_sequence 0 (ws.map String.ofList)]
        exact List.mem_map.mpr ⟨f,mem,rfl⟩
      obtain ⟨w,hw,form⟩ := List.mem_map.mp good
      rw [←form,String.toList_ofList]
      exact (interiorPieceCheck_iff w).mpr (valid w hw)

theorem check_byte_certificate_exactly_matches_independent_producer (b : ByteArray) (tape : List Frame) :
    checkByteCertificate b tape = true ↔ frameOriginal b = some tape :=
  (checkByteCertificate_iff_written_framing _ _).trans (frameOriginal_iff_written_framing _ _).symm

def verifyByteCertifiedOwners (b : ByteArray) (tape : List Frame) : Option File :=
  if checkByteCertificate b tape then decodeOriginalAssociatedFile b else none

theorem different_owner_verification_paths_agree (b : ByteArray) (tape : List Frame) :
    verifyByteCertifiedOwners b tape = verifyOwnerFrames b tape := by
  unfold verifyByteCertifiedOwners verifyOwnerFrames
  cases h : frameOriginal b with
  | none =>
    have miss : checkByteCertificate b tape = false := by
      cases c : checkByteCertificate b tape with
      | false => rfl
      | true =>
        have eq := (check_byte_certificate_exactly_matches_independent_producer b tape).mp c
        rw [h] at eq
        contradiction
    simp [miss]
  | some actual =>
    by_cases accepted : actual = tape
    · subst actual
      have ok := (check_byte_certificate_exactly_matches_independent_producer b tape).mpr h
      simp [ok]
    · have miss : checkByteCertificate b tape = false := by
        cases c : checkByteCertificate b tape with
        | false => rfl
        | true =>
          have eq := (check_byte_certificate_exactly_matches_independent_producer b tape).mp c
          exact False.elim (accepted (Option.some.inj (h.symm.trans eq)))
      simp [miss,accepted]

theorem genuine_raw_certificate_checks_every_original_owner :
    checkByteCertificate actualTwinText.toByteArray actualTwinOwners = true ∧
    checkByteCertificate actualTwinText.toByteArray swappedTwins = false := by
  have good := genuine_fixture_supplies_every_s1_premise
  have framed := original_frames_match_all_authored_owners good.1
  rw [←good.2.1] at framed
  have first := (check_byte_certificate_exactly_matches_independent_producer _ _).mpr framed
  refine ⟨first,?_⟩
  cases q : checkByteCertificate actualTwinText.toByteArray swappedTwins with
  | false => rfl
  | true =>
    have wrong := (check_byte_certificate_exactly_matches_independent_producer _ _).mp q
    have same : actualTwinOwners = swappedTwins := Option.some.inj (framed.symm.trans wrong)
    have ne : actualTwinOwners ≠ swappedTwins := by
      have span : safeLeft.span ≠ safeRight.span := by decide
      have a : actualTwinOwners[7]? = some safeLeft := by decide
      have b : swappedTwins[7]? = some safeRight := by decide
      intro eq
      rw [eq,b] at a
      exact span (congrArg Frame.span (Option.some.inj a).symm)
    exact False.elim (ne same)


def verifyCstFromByteCertificate (b : ByteArray) (tape : List Frame)
    (children : List (Mark × SurfaceA1Goal570.Span)) : Option File := do
  let f ← verifyByteCertifiedOwners b tape
  if checkS1Original f children then some f else none

theorem byte_certified_cst_and_independently_framed_cst_agree
    (b : ByteArray) (tape : List Frame) (children : List (Mark × SurfaceA1Goal570.Span)) :
    verifyCstFromByteCertificate b tape children = verifyFramedCst b tape children := by
  unfold verifyCstFromByteCertificate verifyFramedCst
  rw [different_owner_verification_paths_agree]



end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
