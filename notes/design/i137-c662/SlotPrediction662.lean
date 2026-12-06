import Geometry662
import NameSlots661

namespace I137Terminal661

/-- A separate comparison candidate: choose distinct word positions.
It is not connected to the canonical diagnostic pilot, and whether the
real parser accepts any particular spelling remains an observation. -/
def slotOwner662 (text : String) : Option (Pieces × OwnedTape) := do
  let ts ← tokenize text.toList.length text.toList
  let p ← decompose ts
  if readsSlotLine text then
    let tape ← attach662 ts text.toList
    some (p,cut662 p tape)
  else none

theorem canonical_implies_slot662 (text : String) :
    ByteLineWritten text → SlotLineWritten text := by
  rintro ⟨ts,lex,n,m,r,a,eq,nb,_,nr,na⟩
  exact ⟨ts,lex,n,m,r,a,eq,nb,nr,na⟩

theorem slot_owner_from_written662 (text : String) (h : SlotLineWritten text) :
    ∃ p o, slotOwner662 text = some (p,o) ∧
      OnePhysicalCall text p.binding p.method p.recv p.arg o := by
  have exec := (slot_line_exact _).mpr h
  obtain ⟨ts,lx,n,m,r,a,tEq,_,nr,na⟩ := h
  obtain ⟨tp,att,mt,raw,all⟩ := attach_exact_for_lexed lx
  let p : Pieces := ⟨n,m,r,a⟩
  have pieces : decompose ts = some p := by
    rw [tEq,decompose_complete _ _ _ _ nr na]
  refine ⟨p,cut662 p tp,?_,?_⟩
  · simp [slotOwner662,(tokenizer_exact _ _).mpr lx,pieces,exec,att]
  · exact cut_written p tp text (mt.trans tEq) raw all

theorem slot_owner_limits662 {text : String} {p : Pieces} {o : OwnedTape}
    (h : slotOwner662 text = some (p,o)) :
    SlotLineWritten text ∧ OnePhysicalCall text p.binding p.method p.recv p.arg o := by
  have rd : readsSlotLine text = true := by
    unfold slotOwner662 at h
    obtain ⟨ts,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pcs,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · assumption
    · contradiction
  have w := (slot_line_exact _).mp rd
  obtain ⟨p',o',eq,call⟩ := slot_owner_from_written662 text w
  have eq := Option.some.inj (eq.symm.trans h)
  cases eq
  exact ⟨w,call⟩

theorem slot_owner_same_when_canonical662 (text : String) (w : ByteLineWritten text) :
    slotOwner662 text = owner662 text := by
  rw [slotOwner662,owner662]
  have slotOK := (slot_line_exact _).mpr (canonical_implies_slot662 _ w)
  have ordinary := (written_line_exact _).mpr w
  simp only [slotOK,ordinary,ite_true]

end I137Terminal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Header662

/-- Taken from the same original physical bytes and same independently
verified module seal, with the optional selection of the field-name
slot. Never a new canonical dispatch/diagnostic decision. -/
def predictSlot662 (files : List OriginalFile) (q : OriginalOccurrence) : Option Expected662 := do
  let p ← lexicalPack files q
  let (pre,line) ← sourceSlices files p.call
  if readSeal pre.toList && I137Prefix661.incomingRoot pre.toList then
    let (_,tape) ← slotOwner662 line
    some (expectation662 p.call tape)
  else none

theorem slot_prediction_same_on_canonical662 (files : List OriginalFile)
    (q : OriginalOccurrence) (e : Expected662) (h : predict662 files q = some e) :
    predictSlot662 files q = some e := by
  obtain ⟨p,_,pre,line,_,_,_,_,pack,sl,head,root,lineWritten,_⟩ := predict_has_original_windows h
  have pp := (lexical_pack_exact _ _ _).mpr pack
  have ss := (slices_exact _ _ _ _).mpr sl
  unfold predictSlot662
  unfold predict662 at h
  rw [pp] at h ⊢
  change (sourceSlices files p.call).bind (fun pair =>
      if (readSeal pair.1.toList && I137Prefix661.incomingRoot pair.1.toList) = true then
        (owner662 pair.2).bind (fun x => some (expectation662 p.call x.2)) else none) = some e at h
  change (sourceSlices files p.call).bind (fun pair =>
      if (readSeal pair.1.toList && I137Prefix661.incomingRoot pair.1.toList) = true then
        (slotOwner662 pair.2).bind (fun x => some (expectation662 p.call x.2)) else none) = some e
  rw [ss] at h ⊢
  change (if (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true then
      (owner662 line).bind (fun x => some (expectation662 p.call x.2)) else none) = some e at h
  change (if (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true then
      (slotOwner662 line).bind (fun x => some (expectation662 p.call x.2)) else none) = some e
  rw [slot_owner_same_when_canonical662 _ lineWritten]
  exact h

theorem slot_prediction_fits662 {files : List OriginalFile} {q : OriginalOccurrence}
    {answer : Expected662} (h : predictSlot662 files q = some answer) :
    FitsTerminal662 (span662 answer.original) answer.spans := by
  unfold predictSlot662 at h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pre,line⟩,sl,h⟩ := Option.bind_eq_some_iff.mp h
  change (if (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true then
    (slotOwner662 line).bind (fun pair => some (expectation662 p.call pair.2))
    else none) = some answer at h
  by_cases ok : (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true
  · rw [ite_eq_left ok] at h
    obtain ⟨⟨ps,tape⟩,owner,eq⟩ := Option.bind_eq_some_iff.mp h
    have witness := (I137Terminal661.slot_owner_limits662 owner).2
    rw [← Option.some.inj eq]
    exact literal_geometry662 ((slices_exact _ _ _ _).mp sl) witness
  · rw [ite_eq_right ok] at h
    contradiction

#print axioms I137Terminal661.canonical_implies_slot662
#print axioms I137Terminal661.slot_owner_from_written662
#print axioms I137Terminal661.slot_owner_limits662
#print axioms I137Terminal661.slot_owner_same_when_canonical662
#print axioms slot_prediction_same_on_canonical662
#print axioms slot_prediction_fits662

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
