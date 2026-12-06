import Seam664
import PrefixWindows663
import TerminalSeam661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Prefix661 I137Prefix663

theorem same_slice_from_same_call664 {files : List OriginalFile} {site : FileSite}
    {p line p' line' : String}
    (a : SlicesWritten files site p line) (b : SlicesWritten files site p' line') :
    p = p' ∧ line = line' := by
  exact Prod.mk.inj (Option.some.inj (((slices_exact _ _ _ _).mpr a).symm.trans
    ((slices_exact _ _ _ _).mpr b)))

/-- The whole-file trial and the suffix trial do not read different
inputs at the chosen cut. The exact byte-bearing file and prefix
are inside the relation, not evidence supplied to the prediction. -/
theorem guarded_source_seam664 {files : List OriginalFile} {q : OriginalOccurrence}
    {o : Expected662} (commit : guardedPrediction663 files q = some o) :
    ∃ (f : OriginalFile) (p : PackedEntry) (pre line : String),
      files.filter (fun g => g.path == p.call.path) = [f] ∧
      f.bytes = (pre ++ line ++ "\n").toUTF8 ∧ o.original = p.call ∧
      SlicesWritten files p.call pre line ∧ incomingRootScoped pre.toList = true ∧
      ∀ state,
        readScoped (pre ++ line ++ "\n").toList.length initial
          (pre ++ line ++ "\n").toList = some state ↔
        readScoped (line ++ "\n").toList.length initial (line ++ "\n").toList = some state := by
  obtain ⟨scope,old⟩ := (guarded_prediction_exact663 _ _ _).mp commit
  obtain ⟨pp,pre',line',pack',sl',root'⟩ := scope
  obtain ⟨p,tape,pre,line,_,_,_,_,pack,sl,_,_,_,_,oeq,_⟩ := predict_has_original_windows old
  have same := Option.some.inj (((lexical_pack_exact _ _ _).mpr pack).symm.trans
    ((lexical_pack_exact _ _ _).mpr pack'))
  subst pp
  obtain ⟨pr,ln⟩ := same_slice_from_same_call664 sl sl'
  subst pre'
  subst line'
  have lex := (incoming_scoped_exact _).mpr root'
  obtain ⟨f,fid,raw⟩ := slices_reconstruct sl
  refine ⟨f,p,pre,line,fid,raw,?_,sl,lex,?_⟩
  · rw [oeq]
    rfl
  · intro state
    have h := Seam664.exact_after_root_lf (ys := (line ++ "\n").toList) (u := state) lex
    simpa only [String.append_assoc,String.toList_append,List.append_assoc] using h

#print axioms same_slice_from_same_call664
#print axioms guarded_source_seam664

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
