import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileSound596

/-! Plain source spelling and plain production text tokens differ at the
interpolation marker. This separate check deliberately does not change
SyntaxScope, the existing final target, or the canonical byte decoder. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594

def implBodiesArePlain (f : File) : Bool :=
  f.rows.all fun r =>
    match r.value with
    | .impl d => !d.body.toList.contains '%'
    | _ => true

def decodePlainAssociatedFile (bs : ByteArray) : Option File := do
  let f ← decodeOriginalAssociatedFile bs
  if implBodiesArePlain f then some f else none

theorem decode_plain_body_iff_canonical_and_no_percent (bs : ByteArray) (f : File) :
    decodePlainAssociatedFile bs = some f ↔
      decodeOriginalAssociatedFile bs = some f ∧ implBodiesArePlain f = true := by
  unfold decodePlainAssociatedFile
  cases h : decodeOriginalAssociatedFile bs with
  | none => simp
  | some r =>
    change (if implBodiesArePlain r then some r else none) = some f ↔
      some r = some f ∧ implBodiesArePlain f = true
    constructor
    · intro hit
      split at hit
      · rename_i isPlain
        cases Option.some.inj hit
        exact ⟨rfl,isPlain⟩
      · contradiction
    · rintro ⟨eq,ok⟩
      cases Option.some.inj eq
      exact ite_eq_left ok

theorem plain_decoder_reads_original_canonical_file {bs : ByteArray} {f : File}
    (h : decodePlainAssociatedFile bs = some f) :
    AuthoredFile bs f ∧ implBodiesArePlain f = true := by
  obtain ⟨file,limit⟩ := (decode_plain_body_iff_canonical_and_no_percent _ _).mp h
  exact ⟨authoredAssociatedDecoderSound file,limit⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
