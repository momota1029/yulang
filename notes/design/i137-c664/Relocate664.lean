import OriginalSeam664

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Terminal661 I137Observer662

/-- Witness taking the output and the exact original terminal bytes
from one pipeline; the full prefix is separately scoped. -/
def PredictedFromLine664 (files : List OriginalFile) (q : OriginalOccurrence)
    (line : String) (p : PackedEntry) (o : Expected662) : Prop :=
  ∃ pre pieces tape,
    LexicalPackWritten files q p ∧ SlicesWritten files p.call pre line ∧
    I137Prefix663.incomingRootScoped pre.toList = true ∧
    owner662 line = some (pieces,tape) ∧ o = expectation662 p.call tape

theorem prediction_retains_computed_tape664 (files : List OriginalFile) (q : OriginalOccurrence)
    (o : Expected662) (output : guardedPrediction663 files q = some o) :
    ∃ line p, PredictedFromLine664 files q line p o := by
  obtain ⟨⟨p',pre',line',hp',hs',root'⟩,old⟩ :=
    (guarded_prediction_exact663 _ _ _).mp output
  unfold predict662 at old
  obtain ⟨p,pk,old⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨⟨pre,line⟩,sl,old⟩ := Option.bind_eq_some_iff.mp old
  change (if (I137Header662.readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true then
    (owner662 line).bind (fun pair => some (expectation662 p.call pair.2)) else none)
    = some o at old
  split at old
  · obtain ⟨⟨parts,tape⟩,computed,someEq⟩ := Option.bind_eq_some_iff.mp old
    have hpk := (lexical_pack_exact _ _ _).mp pk
    have hsl := (slices_exact _ _ _ _).mp sl
    have same := Option.some.inj (((lexical_pack_exact _ _ _).mpr hpk).symm.trans
      ((lexical_pack_exact _ _ _).mpr hp'))
    subst p'
    obtain ⟨pr,_⟩ := same_slice_from_same_call664 hsl hs'
    have hm := (I137Prefix663.incoming_scoped_exact _).mpr root'
    exact ⟨line,p,pre,parts,tape,hpk,hsl,pr.symm ▸ hm,computed,(Option.some.inj someEq).symm⟩
  · contradiction

def relative664 (base : Nat) (s : Span) : Span := ⟨s.lo-base,s.hi-base⟩

def relativeChildren664 (e : Expected662) : Three :=
  ⟨relative664 e.original.lo e.spans.recv,
    relative664 e.original.lo e.spans.field,
    relative664 e.original.lo e.spans.arg⟩

private theorem relative_independent_site664 (s t : FileSite) (tape : OwnedTape) :
    relativeChildren664 (expectation662 s tape) = relativeChildren664 (expectation662 t tape) := by
  simp [relativeChildren664,relative664,expectation662,span662,receiverWindow,fieldWindow,
    argumentWindow,physicalWindow]

/-- For two independently read bundles whose terminal lines have the
same byte spelling, the *relative* CST windows agree. This does not
identify original file paths, ordinals, absolute windows, resolution
or static faults between the two bundles. -/
theorem identical_terminal_translation664 (files files' : List OriginalFile)
    (q q' : OriginalOccurrence) (line : String) {p p' : PackedEntry} {o o' : Expected662}
    (left : PredictedFromLine664 files q line p o)
    (right : PredictedFromLine664 files' q' line p' o') :
    relativeChildren664 o = relativeChildren664 o' := by
  obtain ⟨_,a,ta,_,_,_,h,rfl⟩ := left
  obtain ⟨_,b,tb,_,_,_,k,rfl⟩ := right
  have same : (a,ta) = (b,tb) := Option.some.inj (h.symm.trans k)
  cases same
  exact relative_independent_site664 _ _ _

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
#print axioms prediction_retains_computed_tape664
#print axioms identical_terminal_translation664
