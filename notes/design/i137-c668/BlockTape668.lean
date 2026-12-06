import MultiLiteral668

namespace Dots.I137.C668
open Dots.I137.C666.DocJudge
open Dots.I137.C667.Mask

inductive BlockAtom where
  | opened | closed | text
  deriving DecidableEq, Repr

def blockAtom (c : Char) (cs : List Char) : BlockAtom :=
  if c = '/' ∧ cs.head? = some '*' then .opened
  else if c = '*' ∧ cs.head? = some '/' then .closed
  else .text

/-- Independent finite path of a block body, starting after its outer
opener. Extra nesting depth zero denotes the outer block. -/
inductive BlockBody : Nat → List Char → List Char → List Char → Prop
  | finished (s) : BlockBody 0 ('*'::'/'::s) ['*','/'] s
  | nestedOpen {d s owned rest} : BlockBody (d+1) s owned rest →
      BlockBody d ('/'::'*'::s) ('/'::'*'::owned) rest
  | nestedClose {d s owned rest} : BlockBody d s owned rest →
      BlockBody (d+1) ('*'::'/'::s) ('*'::'/'::owned) rest
  | text {d c s owned rest}
      (noOpen : ¬(c = '/' ∧ s.head? = some '*'))
      (noClose : ¬(c = '*' ∧ s.head? = some '/')) :
      BlockBody d s owned rest → BlockBody d (c::s) (c::owned) rest

def attachChars (xs : List Char) : Option (List Char × List Char) →
    Option (List Char × List Char)
  | none => none
  | some (a,b) => some (xs++a,b)

def consumeBlockBody : Nat → Nat → List Char → Option (List Char × List Char)
  | 0,_,_ => none
  | _+1,_,[] => none
  | f+1,d,c::s =>
    match blockAtom c s,d with
    | .opened,_ => attachChars ['/','*'] (consumeBlockBody f (d+1) (s.drop 1))
    | .closed,0 => some (['*','/'],s.drop 1)
    | .closed,k+1 => attachChars ['*','/'] (consumeBlockBody f k (s.drop 1))
    | .text,_ => attachChars [c] (consumeBlockBody f d s)

theorem attach_exact (xs : List Char) (o : Option (List Char × List Char))
    (owned rest : List Char) :
    attachChars xs o = some (owned,rest) ↔
      ∃ a, o = some (a,rest) ∧ owned = xs++a := by
  cases o with
  | none => simp [attachChars]
  | some p =>
    obtain ⟨u,v⟩ := p
    simp [attachChars]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨a,⟨rfl,rfl⟩,rfl⟩
      simp

theorem block_atom_open (c : Char) (s : List Char) :
    blockAtom c s = .opened ↔ c = '/' ∧ s.head? = some '*' := by
  by_cases h : c = '/' ∧ s.head? = some '*'
  · simp [blockAtom,h]
  · unfold blockAtom
    simp [h]
    split <;> simp

theorem block_atom_close (c : Char) (s : List Char) :
    blockAtom c s = .closed ↔ c = '*' ∧ s.head? = some '/' := by
  by_cases h : c = '*' ∧ s.head? = some '/'
  · obtain ⟨rfl,h⟩ := h
    simp [blockAtom,h]
  · unfold blockAtom
    simp [h]
    split <;> simp

theorem block_atom_text (c : Char) (s : List Char) :
    blockAtom c s = .text ↔
      ¬(c = '/' ∧ s.head? = some '*') ∧ ¬(c = '*' ∧ s.head? = some '/') := by
  unfold blockAtom
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i g <;> simp [h,g]

theorem head_exact {s : List Char} {x : Char} (h : s.head? = some x) :
    s = x::s.drop 1 := by
  cases s with
  | nil => simp at h
  | cons a s =>
    simp at h
    simp [h]

theorem block_body_sound {f d s owned rest} (h : consumeBlockBody f d s = some (owned,rest)) :
    BlockBody d s owned rest := by
  induction f generalizing d s owned rest with
  | zero => simp [consumeBlockBody] at h
  | succ f ih =>
    cases s with
    | nil => simp [consumeBlockBody] at h
    | cons c s =>
      unfold consumeBlockBody at h
      cases atom : blockAtom c s with
      | opened =>
        obtain ⟨rfl,tail⟩ := (block_atom_open _ _).mp atom
        obtain ⟨a,sub,rfl⟩ := (attach_exact ['/','*'] _ _ _).mp (by simpa [atom] using h)
        have proof := BlockBody.nestedOpen (ih sub)
        rw [show s = '*'::s.tail from by simpa using head_exact tail]
        exact proof
      | closed =>
        obtain ⟨rfl,tail⟩ := (block_atom_close _ _).mp atom
        cases d with
        | zero =>
          have e : (['*','/'],s.drop 1) = (owned,rest) := by simpa [atom] using h
          cases e
          have ht : '/'::s.tail = s := (show s = '/'::s.tail from by simpa using head_exact tail).symm
          have t : BlockBody 0 ('*'::'/'::s.tail) ['*','/'] s.tail := .finished _
          rw [ht] at t
          simpa using t
        | succ n =>
          obtain ⟨a,sub,rfl⟩ := (attach_exact ['*','/'] _ _ _).mp (by simpa [atom] using h)
          have proof := BlockBody.nestedClose (ih sub)
          rw [show s = '/'::s.tail from by simpa using head_exact tail]
          exact proof
      | text =>
        obtain ⟨a,sub,rfl⟩ := (attach_exact [c] _ _ _).mp (by simpa [atom] using h)
        obtain ⟨o,k⟩ := (block_atom_text _ _).mp atom
        exact .text o k (ih sub)

theorem block_body_complete {d s owned rest} (h : BlockBody d s owned rest)
    (f : Nat) (enough : s.length ≤ f) : consumeBlockBody f d s = some (owned,rest) := by
  induction h generalizing f with
  | finished s =>
    cases f with
    | zero => simp at enough
    | succ f => rfl
  | @nestedOpen d s a t _ ih =>
    cases f with
    | zero => simp at enough
    | succ f =>
      apply (attach_exact ['/','*'] _ _ _).mpr
      exact ⟨a,ih f (by simp at enough; omega),rfl⟩
  | @nestedClose d s a t _ ih =>
    cases f with
    | zero => simp at enough
    | succ f =>
      apply (attach_exact ['*','/'] _ _ _).mpr
      exact ⟨a,ih f (by simp at enough; omega),rfl⟩
  | @text d c s a t op cl _ ih =>
    cases f with
    | zero => simp at enough
    | succ f =>
      have text := (block_atom_text _ _).mpr ⟨op,cl⟩
      have more := ih f (by simp at enough; omega)
      simp [consumeBlockBody,text,more,attachChars]

theorem block_body_partition {d s owned rest} (h : BlockBody d s owned rest) :
    owned ++ rest = s ∧ 2 ≤ owned.length := by
  induction h with
  | finished s => simp
  | nestedOpen h ih | nestedClose h ih =>
    simp only [List.cons_append,List.length_cons]
    exact ⟨by rw [ih.1],by omega⟩
  | text _ _ _ ih =>
    simp only [List.cons_append,List.length_cons]
    exact ⟨by rw [ih.1],by omega⟩

def completeBlock (s : List Char) : Option (List Char × List Char) :=
  match s with
  | '/'::'*'::body => attachChars ['/','*'] (consumeBlockBody body.length 0 body)
  | _ => none

def BlockWritten (s a b : List Char) : Prop :=
  ∃ body owned, s = '/'::'*'::body ∧ a = '/'::'*'::owned ∧ BlockBody 0 body owned b

theorem complete_block_exact (s a b : List Char) :
    completeBlock s = some (a,b) ↔ BlockWritten s a b := by
  constructor
  · intro e
    unfold completeBlock at e
    split at e
    · rename_i body
      have h := (attach_exact ['/','*'] _ _ _).mp e
      obtain ⟨owned,v,k⟩ := h
      exact ⟨body,owned,rfl,k,block_body_sound v⟩
    · contradiction
  · rintro ⟨body,owned,rfl,rfl,good⟩
    exact (attach_exact ['/','*'] _ _ _).mpr
      ⟨owned,block_body_complete good _ (Nat.le_refl _),rfl⟩

theorem complete_block_partition (s a b : List Char) (h : completeBlock s = some (a,b)) :
    a ++ b = s ∧ 4 ≤ a.length := by
  obtain ⟨body,owned,rfl,rfl,trace⟩ := (complete_block_exact _ _ _).mp h
  have parts := block_body_partition trace
  exact ⟨by simp only [List.cons_append]; rw [parts.1],by simp; omega⟩

theorem complete_block_native_partition (raw : String) (a b : List Char)
    (h : completeBlock raw.toList = some (a,b)) :
    raw.toUTF8.data.toList.take (utf8Width a) = encode a ∧
    raw.toUTF8.data.toList.drop (utf8Width a) = encode b := by
  have parts := (complete_block_partition _ _ _ h).1
  have e := congrArg encode parts
  simp only [encode,List.flatMap_append] at e
  have p : encode a ++ encode b = encode raw.toList := e
  rw [← encode_width,raw_bytes_are_encoded,← p]
  simp

#print axioms block_atom_open
#print axioms block_atom_close
#print axioms block_atom_text
#print axioms block_body_sound
#print axioms block_body_complete
#print axioms block_body_partition
#print axioms complete_block_exact
#print axioms complete_block_partition
#print axioms complete_block_native_partition

end Dots.I137.C668
