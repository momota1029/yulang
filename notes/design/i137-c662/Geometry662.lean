import Predict662

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Observer662

private theorem positive_utf8 {s : String} (ne : s ≠ "") : 0 < s.toUTF8.size := by
  apply Nat.pos_of_ne_zero
  intro z
  apply ne
  apply String.isEmpty_iff.mp
  apply String.isEmpty_iff_utf8ByteSize_eq_zero.mpr
  simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using z

private theorem byte_size_append (s t : String) :
    (s ++ t).toUTF8.size = s.toUTF8.size + t.toUTF8.size := by
  simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.size_append]

/-- The executable comparator additionally insists on these geometric
tests to avoid loose window matches. A prediction from original source
automatically satisfies all of them; no range oracle is needed. -/
def FitsTerminal662 (window : Span) (x : Three) : Prop :=
  window.lo < x.recv.lo ∧ x.recv.lo < x.recv.hi ∧ x.recv.hi = x.field.lo ∧
  x.field.lo < x.field.hi ∧ x.field.hi < x.arg.lo ∧ x.arg.lo < x.arg.hi ∧
  x.arg.hi = window.hi

theorem literal_geometry662 {files : List OriginalFile} {site : FileSite}
    {pre line n m : String} {r a : List Token} {p : OwnedTape}
    (sl : SlicesWritten files site pre line) (call : OnePhysicalCall line n m r a p) :
    FitsTerminal662 (span662 site) (expectation662 site p).spans := by
  obtain ⟨hd,rcv,fld,gap,arg,all,spelling⟩ := call
  have hn : p.header ≠ [] := by intro e; simp [e] at hd
  have rn : p.receiver ≠ [] := by intro e; simp [e,recvCore] at rcv
  have fn : p.field ≠ [] := by intro e; simp [e,fieldCore] at fld
  have gn : p.separator ≠ [] := by intro e; simp [e] at gap
  have an : p.argument ≠ [] := by intro e; simp [e,argCore] at arg
  have positive {ps : List SpellingPiece} (ne : ps ≠ [])
      (bel : ∀ x ∈ ps, x ∈ p.pieces) : 0 < (rawOf ps).toUTF8.size :=
    positive_utf8 (raw_nonempty ne (fun x hx => all x (bel x hx)))
  have h0 := positive hn (fun x y => by simp [OwnedTape.pieces,y])
  have r0 := positive rn (fun x y => by simp [OwnedTape.pieces,y])
  have f0 := positive fn (fun x y => by simp [OwnedTape.pieces,y])
  have g0 := positive gn (fun x y => by simp [OwnedTape.pieces,y])
  have a0 := positive an (fun x y => by simp [OwnedTape.pieces,y])
  obtain ⟨f,_,⟨lt,ending,_⟩,_,ln⟩ := sl
  have bound : site.hi ≤ f.bytes.size := by omega
  have width : line.toUTF8.size = site.hi - site.lo := by
    rw [ln.2,ByteArray.size_extract,Nat.min_eq_left bound]
  rw [spelling] at width
  simp only [byte_size_append] at width
  unfold FitsTerminal662 expectation662 span662 receiverWindow fieldWindow argumentWindow physicalWindow
  dsimp
  simp only [byte_size_append]
  refine ⟨by omega,by omega,?_,by omega,by omega,by omega,by omega⟩
  exact True.intro

theorem prediction_fits_terminal662 (files : List OriginalFile) (q : OriginalOccurrence)
    (o : Expected662) (h : predict662 files q = some o) :
    FitsTerminal662 (span662 o.original) o.spans := by
  obtain ⟨p,tape,pre,line,n,m,r,a,pk,sl,sealOK,rootOK,w,call,eq,rcv,fld,arg⟩ :=
    predict_has_original_windows h
  rw [eq]
  exact literal_geometry662 sl call

#print axioms literal_geometry662
#print axioms prediction_fits_terminal662

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
