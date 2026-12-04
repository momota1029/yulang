import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 350000

def readMultiNameFixed (block : String) : Option String := do
  let h::tail := splitAll block "\n" | none
  let r ← parseRole2 h tail
  return r.declaration.name

/-- The frozen whole-file reader rejects as soon as its own dispatch loses
one declaration. Abstract framing equalities avoid unfolding an entire
long literal original in the kernel. -/
theorem decode2_none_of_fixed_row_failure
    {bytes : ByteArray} {txt raw calls recLine pLine cLine : String}
    {blocks rows names2 : List String} {p : Call}
    (utf : String.fromUTF8? bytes = some txt)
    (frame : unframe txt "" "\n" = some raw)
    (sep : splitAll raw "\n\n" = blocks)
    (rev : blocks.reverse = calls :: recLine :: rows.reverse)
    (lines : splitAll calls "\n" = [pLine,cLine])
    (readP : parseCall pLine = some (.call p))
    (readN : (rows.filter declaresMulti).mapM readMultiNameFixed = some names2)
    (readRows : rows.mapM (parseRow2 names2) = none) :
    decode2 bytes = none := by
  simp only [decode2,utf,Option.bind_eq_bind,Option.bind_some,frame,sep,rev,lines,readP,
    List.reverse_reverse]
  change (do
    let multiNames ← (rows.filter declaresMulti).mapM readMultiNameFixed
    let ds ← rows.mapM (parseRow2 multiNames)
    let rec2 ← I121.parseRec recLine
    let co ← parseCall2 cLine
    let f : Source2 := ⟨ds,rec2,p,co⟩
    if f.emit == txt then some f else none) = none
  simp only [readN,Option.bind_eq_bind,Option.bind_some,readRows,Option.bind_none]

/-- Refute the universally quantified frozen forward implication with
one canonical and raw witness lost by its decoder. The proof never
reduces the decidable equality of a concrete report or wire. -/
theorem refute_two_positions_of_reader_failure
    {bytes : ByteArray} {q : Nat} {f : Source2} {p : ProjectionAt}
    {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (raw : RawMulti f p x l r)
    (lost : decode2 bytes = none) : ¬ ScopedTwoOrdinaryStructuralInputsI124 := by
  intro all
  obtain ⟨c,w,_,_,ok⟩ := (all bytes q).1 f can p x l r raw
  change decide ((decode2 bytes >>= fun b => runMulti b q) = some (c,w)) = true at ok
  have accepted := of_decide_eq_true ok
  have empty : (decode2 bytes >>= fun b => runMulti b q) = none := by
    rw [lost]
    rfl
  have impossible := empty.symm.trans accepted
  cases impossible

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
