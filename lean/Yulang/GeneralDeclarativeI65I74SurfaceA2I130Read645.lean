import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Windows645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

private theorem nonempty_identifier645 {n : String} (h : identifier n = true) :
    0 < n.utf8ByteSize := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he : n = "" := String.utf8ByteSize_eq_zero_iff.mp hz
  subst n
  exact Bool.false_ne_true h

/-- In the original argument, all three admitted wrappers have an exact
byte-prefix decomposition around the written released binding. -/
theorem original_read_window645 {d : UpperDoc} {f : Source2} {s : Site}
    (lex : d.Lex) (use : UpperUseWritten d f s) :
    ∃ before c arg, recursiveArgument d.ordinary = some (before,c,arg) ∧
      s.hi ≤ d.emit.toUTF8.size ∧
      d.emit.toUTF8.extract s.lo s.hi = arg.toUTF8 := by
  let start := d.callSitePrefix ++ d.callPrefix ++ d.form.receiver ++ d.callMiddle
  have hstart : d.argumentSite.lo = start.utf8ByteSize := rfl
  have whole : d.emit = start ++ d.ordinary.emit ++ ")\n" := by
    simp [UpperDoc.emit,UpperDoc.callLine,start,String.append_assoc]
  have help (before c a close : String)
      (e : d.ordinary.emit = before ++ c ++ " " ++ a ++ close)
      (id : identifier a = true)
      (inside : s = I122.slice (d.argumentSite.lo + (before ++ c ++ " ").utf8ByteSize) a) :
      s.hi ≤ d.emit.toUTF8.size ∧ d.emit.toUTF8.extract s.lo s.hi = a.toUTF8 := by
    have hs : d.emit = (start ++ (before ++ c ++ " ")) ++ a ++ (close ++ ")\n") := by
      rw [whole,e]
      simp only [String.append_assoc]
    have got := written_slice_from_splice645 hs (nonempty_identifier645 id)
    dsimp only at got
    rw [String.utf8ByteSize_append,← hstart,← inside] at got
    exact got.2
  cases h : d.ordinary with
  | atom n t => simp [UpperUseWritten,h] at use
  | direct c a =>
    have hu : RecArgumentWritten f c a ∧
        s = I122.slice (d.argumentSite.lo + ("" ++ c ++ " ").utf8ByteSize) a := by
      simpa only [UpperUseWritten,h] using use
    have lx := lex.2.2.1
    have id : identifier c = true ∧ identifier a = true := by
      simpa [h,WrittenArg.lex,names] using lx
    exact ⟨"",c,a,rfl,help "" c a "" (by simp [h,WrittenArg.emit]) id.2 hu.2⟩
  | listed c a =>
    have hu : RecArgumentWritten f c a ∧
        s = I122.slice (d.argumentSite.lo + ("[" ++ c ++ " ").utf8ByteSize) a := by
      simpa only [UpperUseWritten,h] using use
    have lx := lex.2.2.1
    have id : identifier c = true ∧ identifier a = true := by
      simpa [h,WrittenArg.lex,names] using lx
    exact ⟨"[",c,a,rfl,help "[" c a "]" (by simp [h,WrittenArg.emit]) id.2 hu.2⟩
  | record label c a =>
    have hu : RecArgumentWritten f c a ∧
        s = I122.slice (d.argumentSite.lo + ("{" ++ label ++ ": " ++ c ++ " ").utf8ByteSize) a := by
      simpa only [UpperUseWritten,h] using use
    have lx := lex.2.2.1
    have id : identifier label = true ∧ identifier c = true ∧ identifier a = true := by
      simpa [h,WrittenArg.lex,names,and_assoc] using lx
    exact ⟨"{" ++ label ++ ": ",c,a,rfl,
      help ("{" ++ label ++ ": ") c a "}" (by simp [h,WrittenArg.emit]) id.2.2 hu.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
