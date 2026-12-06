import TerminalSeam661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Terminal661

private theorem prefix_count (files : List OriginalFile) (site : FileSite)
    (left line : String) (h : SlicesWritten files site left line) :
    left.toUTF8.size = site.lo := by
  obtain ⟨f,_,⟨positive,ending,_⟩,round,_⟩ := h
  have upper : site.lo ≤ f.bytes.size := by omega
  rw [round.2,ByteArray.size_extract,Nat.min_eq_left upper,Nat.sub_zero]

/-- The independently admitted terminal binding cannot have two
different physical offsets in the same original path. -/
theorem physical_terminal_offsets_unique661 (files : List OriginalFile) (s t : FileSite)
    (same : s.path = t.path) (h : AtWritten files s) (j : AtWritten files t) :
    s.lo = t.lo ∧ s.hi = t.hi := by
  obtain ⟨left,line,sl,root,content⟩ := h
  obtain ⟨left',line',sl',root',content'⟩ := j
  obtain ⟨e,_⟩ := terminal_pair_unique files s t same left line left' line'
    sl sl' root.1 root'.1 (written_line_no_LF content) (written_line_no_LF content')
  have start := (prefix_count _ _ _ _ sl).symm.trans ((congrArg (fun x => x.toUTF8.size) e).trans
    (prefix_count _ _ _ _ sl'))
  obtain ⟨f,one,⟨_,last,_⟩,_,_⟩ := sl
  obtain ⟨g,two,⟨_,last',_⟩,_,_⟩ := sl'
  rw [← same] at two
  have fg := (List.cons.inj (one.symm.trans two)).1
  subst g
  exact ⟨start,by omega⟩

/-- Lexical packing itself fixes the original terminal ordinal for one
entry path, independently of later lexical or static-fault acceptance. -/
theorem terminal_ordinal_unique661 (files : List OriginalFile) (q q' : OriginalOccurrence)
    (same : q.path = q'.path) (p p' : PackedEntry)
    (h : LexicalPackWritten files q p) (j : LexicalPackWritten files q' p') : q.row = q'.row := by
  obtain ⟨e,load,packed⟩ := h
  obtain ⟨e',load',packed'⟩ := j
  have sameLoad := (direct_entry_exact files q.path e).mpr load
  have sameLoad' := (direct_entry_exact files q'.path e').mpr load'
  rw [← same] at sameLoad'
  have eq := Option.some.inj (sameLoad.symm.trans sameLoad')
  subst e'
  obtain ⟨s,rows,guard,_⟩ := packed
  obtain ⟨s',rows',guard',_⟩ := packed'
  have eqRows := Option.some.inj (((scope_rows_exact e s).mpr rows).symm.trans
    ((scope_rows_exact e s').mpr rows'))
  subst s'
  exact guard.2.2.2.1.trans guard'.2.2.2.1.symm

/-- Two accepted static submissions cannot cite different ordinals of
the same original path by substituting an identical-looking line. -/
theorem admitted_static_addresses_unique661 (files : List OriginalFile)
    (q q' : OriginalOccurrence) (same : q.path = q'.path) (ds ds' : List MethodFault)
    (check : checkPilot661 files q (.staticRejected ds) = true)
    (check' : checkPilot661 files q' (.staticRejected ds') = true) :
    q.row = q'.row := by
  obtain ⟨_,p,pack,_⟩ := (diagnostic_iff _ _ _).mp check
  obtain ⟨_,p',pack',_⟩ := (diagnostic_iff _ _ _).mp check'
  exact terminal_ordinal_unique661 files q q' same p p' pack pack'

#print axioms physical_terminal_offsets_unique661
#print axioms terminal_ordinal_unique661
#print axioms admitted_static_addresses_unique661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
