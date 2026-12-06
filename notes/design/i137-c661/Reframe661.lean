import Audit.I136C651LiteralBlocks

import Lean
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open I125Upper643

/-- Audit-only alias of the old frozen lexical block recorder. This is
an elaborated ordinary constant application, not an extra axiom. -/
private def oldLocate661 : OriginalFile → List String → Nat → Nat → List Block := by
  run_tac
    let pre := Lean.Name.num `_private.Yulang.GeneralDeclarativeI65I74SurfaceA2I131Loader648 0
    let full := pre ++ `Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.locateBlocks
    Lean.Elab.Tactic.closeMainGoal `oldLocate (Lean.mkConst full)

private theorem locate_keeps_text (file : OriginalFile) (xs : List String) (r p : Nat) :
    (oldLocate661 file xs r p).map (·.text) = xs := by
  induction xs generalizing r p with
  | nil => rfl
  | cons a as ih =>
    change a :: (oldLocate661 file as (r+1) (p+a.utf8ByteSize+2)).map (·.text) = a::as
    rw [ih]

private theorem suffix_unframe {text body : String}
    (h : unframe text "" "\n" = some body) : text = body ++ "\n" := by
  change (stripListPrefix ['\n'] text.toList.reverse).bind
    (fun bs => some (String.ofList bs.reverse)) = some body at h
  obtain ⟨rest,read,same⟩ := Option.bind_eq_some_iff.mp h
  unfold stripListPrefix at read
  split at read
  next found =>
    have byts : text.toList.reverse.take 1 = ['\n'] := beq_iff_eq.mp found
    have cut := List.take_append_drop 1 text.toList.reverse
    have rr : text.toList.reverse.drop 1 = rest := Option.some.inj read
    rw [byts,rr] at cut
    rw [← Option.some.inj same]
    apply String.toList_inj.mp
    simpa using (congrArg List.reverse cut).symm
  · contradiction

theorem raw_joined_blocks {file : OriginalFile} {bs : List Block} {text : String}
    (d : String.fromUTF8? file.bytes = some text) (h : BlocksWritten file bs) :
    text = String.intercalate "\n\n" (bs.map (·.text)) ++ "\n" := by
  obtain ⟨t,body,dec,framed,_,bodyEq,_,bsEq,_⟩ := h
  have same := Option.some.inj (d.symm.trans dec)
  subst t
  change bs = oldLocate661 file (splitAll body "\n\n") 0 0 at bsEq
  rw [bsEq, locate_keeps_text, ← bodyEq]
  exact suffix_unframe framed

#print axioms raw_joined_blocks

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
