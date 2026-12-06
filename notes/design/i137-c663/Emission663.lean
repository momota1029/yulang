import PrefixWindows663

namespace Emission663

open I137Observer662

inductive Event where
  | start (tag : Level) | finish | raw (bytes : ByteArray)

structure Frame where
  tag : Level
  start : Nat
  revChildren : List Node

structure Cursor where
  next : Nat
  stack : List Frame
  revNodes : List Node

def step (cursor : Cursor) : Event → Option Cursor
  | .raw bs => some {cursor with next := cursor.next + bs.size}
  | .start k => some {cursor with stack := ⟨k,cursor.next,[]⟩ :: cursor.stack}
  | .finish =>
    match cursor.stack with
    | [] => none
    | frame :: rest =>
      let child := Node.branch frame.tag ⟨frame.start,cursor.next⟩ frame.revChildren.reverse
      match rest with
      | [] => some ⟨cursor.next,[],child::cursor.revNodes⟩
      | r::rs => some ⟨cursor.next,{r with revChildren := child::r.revChildren}::rs,cursor.revNodes⟩

def run : Cursor → List Event → Option Cursor
  | cursor, [] => some cursor
  | cursor, e::es => (step cursor e).bind (fun c => run c es)

def interpret (first : Nat) (es : List Event) : Option (Nat × List Node) := do
  let end' ← run ⟨first,[],[]⟩ es
  if end'.stack.isEmpty then some (end'.next,end'.revNodes.reverse) else none

structure Raw where
  leader : ByteArray
  recv : ByteArray
  field : ByteArray
  gap : ByteArray
  arg : ByteArray

def Raw.bytes (r : Raw) : ByteArray := r.leader ++ r.recv ++ r.field ++ r.gap ++ r.arg

/-- An elided header and the BindingBody receiver-leading bytes are
both emitted before OperatorChain in this projected stream. Argument-leading bytes precede MlArgument but
not its enclosing chain. The fixed dot and its field name form one
contiguous FieldTail. Model deliberately elides internal child nodes
of the two parenthesized expressions. -/
def events (s : Raw) : List Event :=
  [.raw s.leader,.start .chain,.start .parens,.raw s.recv,.finish,
   .start .field,.raw s.field,.finish,.raw s.gap,
   .start .mlargument,.start .chain,.start .parens,.raw s.arg,.finish,
   .finish,.finish,.finish]

def windows (first : Nat) (s : Raw) : Three :=
  let r := first+s.leader.size
  let f := r+s.recv.size
  let q := f+s.field.size
  let a := q+s.gap.size
  ⟨⟨r,f⟩,⟨f,q⟩,⟨a,a+s.arg.size⟩⟩

def children (t : Three) : List Node :=
  [.branch .chain ⟨t.recv.lo,t.arg.hi⟩ [
    .branch .parens t.recv [],.branch .field t.field [],
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]

theorem modeled_emission_computes_original_windows (first : Nat) (raw : Raw) :
    interpret first (events raw) = some ((windows first raw).arg.hi,children (windows first raw)) := rfl

theorem terminal_end_conserves_utf8_bytes (first : Nat) (raw : Raw) :
    (windows first raw).arg.hi = first + raw.bytes.size := by
  unfold windows Raw.bytes
  simp only [ByteArray.size_append]
  omega

theorem emitted_children_match_single_owner_for_a_clean_projection (first : Nat)
    (raw : Raw) (ord : Nat) :
    compare ⟨first,first + raw.bytes.size⟩
      [⟨ord,first,children (windows first raw)⟩] (some []) (windows first raw) = true := by
  have owns : topCall ⟨ord,first,children (windows first raw)⟩ (windows first raw) :=
    ⟨_,[],[],_,[],rfl⟩
  apply (compare_exact _ _ _ _).mpr
  refine ⟨⟨ord,first,children (windows first raw)⟩,?_,owns,[],rfl,?_⟩
  · simp
  · simp

/-- Pack the separator into the model's argument payload. Total bytes are
identical, but when the gap is nonempty, the arg range would now begin
earlier. This also covers a multibyte comment as a gap in the abstract
emission policy; acceptance of comments is a separate grammar question. -/
def moveGapIntoArg (r : Raw) : Raw :=
  {r with gap := ByteArray.empty, arg := r.gap ++ r.arg}

theorem move_leading_changes_range_not_bytes (s : Raw) (first : Nat)
    (nonempty : 0 < s.gap.size) :
    (moveGapIntoArg s).bytes = s.bytes ∧
      (windows first (moveGapIntoArg s)).arg.hi = (windows first s).arg.hi ∧
      (windows first (moveGapIntoArg s)).arg.lo < (windows first s).arg.lo := by
  have eq : (moveGapIntoArg s).bytes = s.bytes := by
    simp [Raw.bytes,moveGapIntoArg,ByteArray.append_assoc]
  refine ⟨eq,?_,?_⟩
  · simp only [terminal_end_conserves_utf8_bytes,eq]
  · simpa [windows,moveGapIntoArg] using nonempty

theorem misplaced_gap_would_fail_owner_windows (s : Raw) (first i : Nat)
    (nonempty : 0 < s.gap.size) :
    compare ⟨first, first + s.bytes.size⟩
      [⟨i,first,children (windows first (moveGapIntoArg s))⟩]
      (some []) (windows first s) = false := by
  have a := (move_leading_changes_range_not_bytes s first nonempty).2.2
  have neq : windows first (moveGapIntoArg s) ≠ windows first s := by
    intro eq
    rw [eq] at a
    exact (Nat.lt_irrefl _) a
  unfold I137Observer662.compare
  have p : extract ⟨i,first,children (windows first (moveGapIntoArg s))⟩ =
      some (windows first (moveGapIntoArg s)) :=
    (extract_same_owner_iff _ _).mpr ⟨_,[],[],_,[],rfl⟩
  simp [p,neq]

end Emission663

#print axioms Emission663.modeled_emission_computes_original_windows
#print axioms Emission663.terminal_end_conserves_utf8_bytes
#print axioms Emission663.emitted_children_match_single_owner_for_a_clean_projection
#print axioms Emission663.move_leading_changes_range_not_bytes
#print axioms Emission663.misplaced_gap_would_fail_owner_windows

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Observer662

def rawCall663 (p : OwnedTape) : Emission663.Raw :=
  ⟨(rawOf p.header).toUTF8,(rawOf p.receiver).toUTF8,(rawOf p.field).toUTF8,
    (rawOf p.separator).toUTF8,(rawOf p.argument).toUTF8⟩

theorem emitted_ranges_agree_with_original_tape663 (site : FileSite) (p : OwnedTape) :
    Emission663.windows site.lo (rawCall663 p) = (expectation662 site p).spans := by
  unfold Emission663.windows rawCall663 expectation662 receiverWindow fieldWindow argumentWindow
    span662 physicalWindow
  simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.size_append,
    Nat.add_assoc]

/-- If the source-only guarded prediction succeeds, an emission trace of
the projected scoped shape would generate exactly the expected child
windows. This is not a theorem that Rust takes that trace; that is the
remaining branch-to-emission obligation. -/
theorem expected_observation_uses_real_tape663 (files : List OriginalFile) (q : OriginalOccurrence)
    (o : Expected662) (h : guardedPrediction663 files q = some o) :
    ∃ p tape pre line n m r a,
      LexicalPackWritten files q p ∧ SlicesWritten files p.call pre line ∧
      OnePhysicalCall line n m r a tape ∧
      Emission663.interpret p.call.lo (Emission663.events (rawCall663 tape)) =
        some (p.call.hi,Emission663.children o.spans) := by
  have prior := ((guarded_prediction_exact663 _ _ _).mp h).2
  have geo := prediction_fits_terminal662 _ _ _ prior
  obtain ⟨p,tape,pre,line,n,m,r,a,pack,sl,_,_,_,call,eq,_⟩ :=
    predict_has_original_windows prior
  refine ⟨p,tape,pre,line,n,m,r,a,pack,sl,call,?_⟩
  rw [Emission663.modeled_emission_computes_original_windows,emitted_ranges_agree_with_original_tape663,← eq]
  have width := geo.2.2.2.2.2.2
  rw [width,eq]
  rfl

#print axioms emitted_ranges_agree_with_original_tape663
#print axioms expected_observation_uses_real_tape663

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
