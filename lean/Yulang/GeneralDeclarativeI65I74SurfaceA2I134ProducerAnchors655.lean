import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ProjectionWindow655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C653

-- The round-trip of the existing byte scanner; the original ByteToken623
-- proof is private to that module.
private theorem divide_ne_nil655 (fuel : Nat) (p xs rev : List Char) :
    divide fuel p xs rev ≠ [] := by
  induction fuel generalizing xs rev with
  | zero => simp [divide]
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      rw [divide]
      split
      · simp
      · exact ih _ _

/-- Joining all of the divided pieces preserves the input, with the
pending reversed prefix restored, even if the scan has short fuel. -/
private theorem divide_join655 (fuel : Nat) (p : List Char) (xs rev : List Char) :
    List.intercalate p (divide fuel p xs rev) = rev.reverse ++ xs := by
  induction fuel generalizing xs rev with
  | zero => simp [divide]
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      rw [divide]
      split
      · rename_i hs
        have nonEmpty : divide n p ((x::xs).drop p.length) [] ≠ [] := divide_ne_nil655 n p ((x::xs).drop p.length) []
        have splice : p ++ (x :: xs).drop p.length = x :: xs := by
          have hh := beq_iff_eq.mp hs
          calc
            p ++ (x::xs).drop p.length = (x::xs).take p.length ++ (x::xs).drop p.length :=
              congrArg (· ++ (x::xs).drop p.length) hh.symm
            _ = x::xs := List.take_append_drop _ _
        cases eq : divide n p ((x::xs).drop p.length) [] with
        | nil => contradiction
        | cons a rest =>
          have h := ih ((x::xs).drop p.length) []
          simp only [eq,List.reverse_nil,List.nil_append] at h
          rw [List.intercalate_cons_cons,h,List.append_assoc,splice]
      · rw [ih]
        simp [List.reverse_cons,List.append_assoc]

private theorem join_split_all655 (s sep : String) :
    String.intercalate sep (splitAll s sep) = s := by
  apply String.toList_injective
  simp only [String.toList_intercalate,splitAll,List.map_map,Function.comp_def,String.toList_ofList]
  simpa using divide_join655 s.toList.length sep.toList s.toList []


private theorem cut_two_lines655 {s a b : String} (h : split2 s "\n" = some (a,b)) :
    s = a ++ ("\n" ++ b) := by
  unfold split2 at h
  split at h
  · rename_i u v eq
    have same := Option.some.inj h
    cases same
    have round := join_split_all655 s "\n"
    rw [eq] at round
    simpa [String.intercalate_cons_cons,String.append_assoc] using round.symm
  · contradiction

private theorem located_entry_core655 {files : List OriginalFile} {q : OriginalOccurrence}
    {e : ReadEntry} (entry : EntryReadWritten files q.path e)
    {b : Block} (core : b ∈ e.core) :
    WindowInOriginal files b.text.toUTF8 b.origin := by
  obtain ⟨_,uniq,⟨bs,blocks,_,rest⟩,_,_,_⟩ := entry
  have raw : b ∈ bs := List.mem_of_mem_drop (rest ▸ core)
  obtain ⟨_,_,_,_,_,_,_,_,windows⟩ := blocks
  obtain ⟨name,lo,hi,read⟩ := windows b raw
  have got : e.file ∈ files.filter (fun f => f.path == q.path) := by simp [uniq]
  have ep := beq_iff_eq.mp (List.mem_filter.mp got).2
  exact ⟨e.file,by rw [name,ep]; exact uniq,lo,hi,read⟩

/-- The original recursive declaration and the first line of the terminal
pair are independently pinned. The row argument of the second line is not
used as a recursive consumer. -/
theorem original_producer_anchors655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) :
    ∃ (recursive : FileSite) (terminalPair : Block),
      WindowInOriginal files p.source.recursion.emit.toUTF8 recursive ∧
      WindowInOriginal files p.source.producer.emit.toUTF8
        (afterPrefix655 terminalPair.origin "" p.source.producer.emit) ∧
      ∃ second, split2 terminalPair.text "\n" = some (p.source.producer.emit,second) := by
  obtain ⟨e,_,_,entry,⟨⟨stub,stubWritten,what⟩,_,_⟩⟩ := pre
  obtain ⟨calls,recur,rest,one,two,order,split,_,_,recurEmit,callEmit,_,_,_⟩ := stubWritten
  have inCalls : calls ∈ e.core := List.mem_reverse.mp (by simp [order])
  have inRecur : recur ∈ e.core := List.mem_reverse.mp (by simp [order])
  have sourceCall : p.source.producer = stub.release := by simp [what,producerView655]
  have sourceRec : p.source.recursion = stub.recurse := by simp [what,producerView655]
  rw [sourceCall,sourceRec]
  refine ⟨recur.origin,calls,?_,?_,two,by simpa [callEmit] using split⟩
  · rw [← recurEmit]
    exact located_entry_core655 entry inRecur
  · have raw := located_entry_core655 entry inCalls
    have cut := cut_two_lines655 split
    have located : calls.text = "" ++ (stub.release.emit ++ ("\n" ++ two)) := by
      simpa [callEmit] using cut
    have pos : 0 < stub.release.emit.utf8ByteSize := by
      simp only [Call.emit,String.utf8ByteSize_append]
      have n : "my ".utf8ByteSize = 3 := rfl
      omega
    exact exact_lexical_subwindow655 raw located pos

structure ProducerAnchors655 where
  recursive : FileSite
  release : FileSite
  deriving DecidableEq, Repr

def readProducerAnchors655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) : Option ProducerAnchors655 := do
  let e ← readEntry files q.path
  let calls :: recur :: _ := e.core.reverse | none
  let r ← certifySlice files recur.origin p.source.recursion.emit
  let c ← certifySlice files (afterPrefix655 calls.origin "" p.source.producer.emit)
    p.source.producer.emit
  return ⟨r,c⟩

theorem original_producer_anchors_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) :
    ∃ a, readProducerAnchors655 files q p = some a ∧
      WindowInOriginal files p.source.recursion.emit.toUTF8 a.recursive ∧
      WindowInOriginal files p.source.producer.emit.toUTF8 a.release := by
  obtain ⟨e,t,row,entry,prod⟩ := pre
  obtain ⟨⟨stub,stubWritten,what⟩,_,_⟩ := prod
  obtain ⟨calls,recur,rest,one,two,order,split,_,_,recurEmit,callEmit,_,_,_⟩ := stubWritten
  have inCalls : calls ∈ e.core := List.mem_reverse.mp (by simp [order])
  have inRecur : recur ∈ e.core := List.mem_reverse.mp (by simp [order])
  have sourceCall : p.source.producer = stub.release := by simp [what,producerView655]
  have sourceRec : p.source.recursion = stub.recurse := by simp [what,producerView655]
  have recWin : WindowInOriginal files p.source.recursion.emit.toUTF8 recur.origin := by
    rw [sourceRec,← recurEmit]
    exact located_entry_core655 entry inRecur
  let releaseSite := afterPrefix655 calls.origin "" p.source.producer.emit
  have raw := located_entry_core655 entry inCalls
  have cut := cut_two_lines655 split
  have located : calls.text = "" ++ (p.source.producer.emit ++ ("\n" ++ two)) := by
    simpa [sourceCall,callEmit] using cut
  have pos : 0 < p.source.producer.emit.utf8ByteSize := by
    simp only [Call.emit,String.utf8ByteSize_append]
    have n : "my ".utf8ByteSize = 3 := rfl
    omega
  have releaseWin : WindowInOriginal files p.source.producer.emit.toUTF8 releaseSite :=
    exact_lexical_subwindow655 raw located pos
  have file := (direct_entry_exact _ _ _).mpr entry
  have recOK := (certify_original_exact _ _ _ _).mpr ⟨rfl,recWin⟩
  have callOK := (certify_original_exact _ _ _ _).mpr ⟨rfl,releaseWin⟩
  exact ⟨⟨recur.origin,releaseSite⟩,by
    simp [readProducerAnchors655,file,order,recOK,callOK,releaseSite],recWin,releaseWin⟩


def checkFinalProducerAnchors655 (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (a : ProducerAnchors655) : Bool :=
  checkFinalView655 files q v &&
    decide ((retainedUpperOf655 v).bind (readProducerAnchors655 files q) = some a)

theorem checked_producer_anchors_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (accepted : FinalViewWritten655 files q v)
    {p : UpperProducer655} (inUpper : retainedUpperOf655 v = some p) :
    ∃ a, checkFinalProducerAnchors655 files q v a = true ∧
      WindowInOriginal files p.source.recursion.emit.toUTF8 a.recursive ∧
      WindowInOriginal files p.source.producer.emit.toUTF8 a.release := by
  cases kind : v.ruling with
  | delayed d => simp [retainedUpperOf655,kind] at inUpper
  | prior b =>
    have retained := accepted.1
    rw [kind] at retained
    have verified : AttestedPriorityWritten655 files q b := retained
    have origin := retained_producer_origin655 verified.1
      (by simpa [retainedUpperOf655,kind] using inUpper)
    obtain ⟨a,read,recOrig,callOrig⟩ := original_producer_anchors_total655 origin
    refine ⟨a,?_,recOrig,callOrig⟩
    simp [checkFinalProducerAnchors655,(checked_final_view_exact655 _ _ _).mpr accepted,inUpper,read]

def ProducerAnchorsWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) (a : ProducerAnchors655) : Prop :=
  ∃ (e : ReadEntry) (calls recur : Block) (rest : List Block),
    EntryReadWritten files q.path e ∧ e.core.reverse = calls :: recur :: rest ∧
      a.recursive = recur.origin ∧
      a.release = afterPrefix655 calls.origin "" p.source.producer.emit ∧
      WindowInOriginal files p.source.recursion.emit.toUTF8 a.recursive ∧
      WindowInOriginal files p.source.producer.emit.toUTF8 a.release

theorem producer_anchors_read_exact655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} {a : ProducerAnchors655} :
    readProducerAnchors655 files q p = some a ↔ ProducerAnchorsWritten655 files q p a := by
  constructor
  · intro read
    unfold readProducerAnchors655 at read
    obtain ⟨e,rd,tail⟩ := Option.bind_eq_some_iff.mp read
    split at tail
    · rename_i calls recur rest order
      obtain ⟨r,rr,c,cr,done⟩ :=
        (Option.bind_eq_some_iff.mp tail).imp (fun a h => And.intro h.1 (Option.bind_eq_some_iff.mp h.2))
      cases Option.some.inj done
      obtain ⟨rl,rw⟩ := (certify_original_exact _ _ _ _).mp rr
      obtain ⟨cl,cw⟩ := (certify_original_exact _ _ _ _).mp cr
      exact ⟨e,calls,recur,rest,(direct_entry_exact _ _ _).mp rd,order,rl,cl,rw,cw⟩
    · contradiction
  · rintro ⟨e,calls,recur,rest,entry,order,rl,cl,rw,cw⟩
    have rd := (direct_entry_exact _ _ _).mpr entry
    have rr := (certify_original_exact _ _ _ _).mpr ⟨rl,rw⟩
    have cr := (certify_original_exact _ _ _ _).mpr ⟨cl,cw⟩
    cases a
    simp [readProducerAnchors655,rd,order,rr,cr]

theorem checked_producer_anchors_exact655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} {a : ProducerAnchors655} :
    checkFinalProducerAnchors655 files q v a = true ↔
      FinalViewWritten655 files q v ∧
        ∃ p, retainedUpperOf655 v = some p ∧ ProducerAnchorsWritten655 files q p a := by
  simp only [checkFinalProducerAnchors655, Bool.and_eq_true,decide_eq_true_eq,
    checked_final_view_exact655, Option.bind_eq_some_iff,producer_anchors_read_exact655]

theorem checked_producer_anchor_pair_unique655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v₁ v₂ : FinalView655} {a₁ a₂ : ProducerAnchors655}
    (h₁ : checkFinalProducerAnchors655 files q v₁ a₁ = true)
    (h₂ : checkFinalProducerAnchors655 files q v₂ a₂ = true) :
    v₁ = v₂ ∧ a₁ = a₂ := by
  have v₁r := (checked_producer_anchors_exact655.mp h₁).1
  have v₂r := (checked_producer_anchors_exact655.mp h₂).1
  have eq : v₁ = v₂ := Option.some.inj
    (((final_view_exact655 _ _ _).mpr v₁r).symm.trans ((final_view_exact655 _ _ _).mpr v₂r))
  cases eq
  have x₁ := (Bool.and_eq_true_iff.mp h₁).2
  have x₂ := (Bool.and_eq_true_iff.mp h₂).2
  exact ⟨rfl,Option.some.inj ((of_decide_eq_true x₁).symm.trans (of_decide_eq_true x₂))⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
