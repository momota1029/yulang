import Tape662
import Yulang.I137C662Scoped

namespace I137Terminal661

theorem written_from_owner662 {text : String} {p : Pieces} {o : OwnedTape}
    (h : owner662 text = some (p,o)) :
    ByteLineWritten text ∧ OnePhysicalCall text p.binding p.method p.recv p.arg o := by
  have rd : readLine text = true := by
    unfold owner662 at h
    obtain ⟨ts,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pcs,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · assumption
    · contradiction
  have w := (written_line_exact _).mp rd
  obtain ⟨p',o',eq,call⟩ := owner662_from_written text w
  have eq := Option.some.inj (eq.symm.trans h)
  cases eq
  exact ⟨w,call⟩

end I137Terminal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Header662 I137Observer662

structure Expected662 where
  original : FileSite
  spans : Three
  deriving Repr, DecidableEq

def span662 (s : FileSite) : Span := ⟨s.lo,s.hi⟩

def expectation662 (s : FileSite) (tape : OwnedTape) : Expected662 :=
  ⟨s,span662 (receiverWindow s tape),span662 (fieldWindow s tape),span662 (argumentWindow s tape)⟩

/-- The exact original file and the occurrence are the only inputs.
It is possible to calculate this independently of dispatch and faults. -/
def predict662 (files : List OriginalFile) (q : OriginalOccurrence) : Option Expected662 := do
  let p ← lexicalPack files q
  let (pre,line) ← sourceSlices files p.call
  if readSeal pre.toList && I137Prefix661.incomingRoot pre.toList then
    let (_,tape) ← owner662 line
    some (expectation662 p.call tape)
  else none

/-- Full original authoring and source windows, not merely a matching
byte count or an externally supplied parser position. -/
def Predicted662 (files : List OriginalFile) (q : OriginalOccurrence)
    (answer : Expected662) : Prop :=
  ∃ p tape pre line n m r a,
    LexicalPackWritten files q p ∧ SlicesWritten files p.call pre line ∧
    WrittenSeal pre.toList ∧ I137Prefix661.RootWritten pre.toList ∧
    ByteLineWritten line ∧ OnePhysicalCall line n m r a tape ∧
    answer = expectation662 p.call tape ∧
    WindowInOriginal files (rawOf tape.receiver).toUTF8 (receiverWindow p.call tape) ∧
    WindowInOriginal files (rawOf tape.field).toUTF8 (fieldWindow p.call tape) ∧
    WindowInOriginal files (rawOf tape.argument).toUTF8 (argumentWindow p.call tape)

private theorem exact_parts {files : List OriginalFile} {site : FileSite}
    {pre line n m : String} {r a : List Token} {p : OwnedTape}
    (sl : SlicesWritten files site pre line) (call : OnePhysicalCall line n m r a p) :
    WindowInOriginal files (rawOf p.receiver).toUTF8 (receiverWindow site p) ∧
    WindowInOriginal files (rawOf p.field).toUTF8 (fieldWindow site p) ∧
    WindowInOriginal files (rawOf p.argument).toUTF8 (argumentWindow site p) := by
  obtain ⟨_,rcv,fld,_,arg,all,spelling⟩ := call
  have recvNe : p.receiver ≠ [] := by intro e; simp [e,recvCore] at rcv
  have fieldNe : p.field ≠ [] := by intro e; simp [e,fieldCore] at fld
  have argNe : p.argument ≠ [] := by intro e; simp [e,argCore] at arg
  have recvBytes := raw_nonempty recvNe (fun t ht => all t (by simp [OwnedTape.pieces,ht]))
  have fieldBytes := raw_nonempty fieldNe (fun t ht => all t (by simp [OwnedTape.pieces,ht]))
  have argBytes := raw_nonempty argNe (fun t ht => all t (by simp [OwnedTape.pieces,ht]))
  refine ⟨?_,?_,?_⟩
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header) (rawOf p.receiver)
      (rawOf p.field ++ rawOf p.separator ++ rawOf p.argument) sl
      (by simpa [String.append_assoc] using spelling) recvBytes
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header ++ rawOf p.receiver) (rawOf p.field)
      (rawOf p.separator ++ rawOf p.argument) sl
      (by simpa [String.append_assoc] using spelling) fieldBytes
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header ++ rawOf p.receiver ++ rawOf p.field ++ rawOf p.separator)
      (rawOf p.argument) "" sl (by simpa using spelling) argBytes

theorem predict_has_original_windows {files : List OriginalFile} {q : OriginalOccurrence}
    {answer : Expected662} (h : predict662 files q = some answer) :
    Predicted662 files q answer := by
  unfold predict662 at h
  obtain ⟨p,pack,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pre,line⟩,sl,h⟩ := Option.bind_eq_some_iff.mp h
  change (if (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true then
    (owner662 line).bind (fun pair => some (expectation662 p.call pair.2))
    else none) = some answer at h
  by_cases ok : (readSeal pre.toList && I137Prefix661.incomingRoot pre.toList) = true
  · rw [ite_eq_left ok] at h
    obtain ⟨⟨pieces,tape⟩,owner,eq⟩ := Option.bind_eq_some_iff.mp h
    rw [Bool.and_eq_true] at ok
    have sl := (slices_exact _ _ _ _).mp sl
    have proof := written_from_owner662 owner
    exact ⟨p,tape,pre,line,pieces.binding,pieces.method,pieces.recv,pieces.arg,
      (lexical_pack_exact _ _ _).mp pack,sl,(read_seal_iff _).mp ok.1,
      (I137Prefix661.root_exact _).mp ok.2,proof.1,proof.2,
      (Option.some.inj eq).symm,exact_parts sl proof.2⟩
  · rw [ite_eq_right ok] at h
    contradiction

theorem predict_iff_sealed_occurrence (files : List OriginalFile) (q : OriginalOccurrence) :
    (∃ answer, predict662 files q = some answer) ↔ OccurrenceWritten files q ∧ SealedInput files q := by
  constructor
  · rintro ⟨out,got⟩
    obtain ⟨p,_,pre,line,_,_,_,_,pack,sl,marked,lex,term,_⟩ := predict_has_original_windows got
    exact ⟨⟨p,pack,pre,line,sl,lex,term⟩,⟨p,pack,pre,line,sl,marked⟩⟩
  · rintro ⟨⟨p,pack,pre,line,sl,lex,written⟩,p',scope,pre',line',sl',marked⟩
    have same := Option.some.inj (((lexical_pack_exact _ _ _).mpr scope).symm.trans
      ((lexical_pack_exact _ _ _).mpr pack))
    subst p'
    have eq := Option.some.inj (((slices_exact _ _ _ _).mpr sl').symm.trans
      ((slices_exact _ _ _ _).mpr sl))
    cases eq
    obtain ⟨ps,tape,read,_⟩ := owner662_from_written line written
    refine ⟨expectation662 p.call tape,?_⟩
    simp [predict662,(lexical_pack_exact _ _ _).mpr pack,(slices_exact _ _ _ _).mpr sl,
      (read_seal_iff _).mpr marked,(I137Prefix661.root_exact _).mpr lex,read]

/-- Read-only comparison interface to a same-parse observer, not a claim
that an arbitrary projected snapshot really came from Rust. -/
def comparePredicted662 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) : Bool :=
  (predict662 files q).any fun o => I137Observer662.compare (span662 o.original) bs rs o.spans

theorem compare_predict_iff (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    comparePredicted662 files q bs rs = true ↔
      ∃ e, predict662 files q = some e ∧ Predicted662 files q e ∧
        SameOwner (span662 e.original) bs rs e.spans := by
  unfold comparePredicted662
  cases h : predict662 files q with
  | none => simp
  | some p => simp [compare_exact,predict_has_original_windows h]

#print axioms I137Terminal661.written_from_owner662
#print axioms predict_has_original_windows
#print axioms predict_iff_sealed_occurrence
#print axioms compare_predict_iff

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
