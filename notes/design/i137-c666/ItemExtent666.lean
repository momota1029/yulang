import Std

namespace Dots.I137.C666.Extent

structure ByteRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Extent where
  physical : ByteRange
  leading : ByteRange
  remaining : ByteRange
  payload : ByteRange
  deriving DecidableEq, Repr

def size (parts : List String) : Nat :=
  (parts.map String.utf8ByteSize).sum

theorem size_append (a b : List String) : size (a++b) = size a+size b := by
  simp [size,List.sum_append]

/-- Local meaning of Item.extent after the lexical owner has supplied the
physical leading sequence, number of parts already emitted, payload and
its successor coordinate. Other Rust failure/overflow checks are not
simulated by natural-number addition. -/
def fromParts (parts : List String) (emitted : Nat) (body : String) (successor : Nat) :
    Option Extent :=
  let l := size parts
  let w := body.utf8ByteSize
  if emitted ≤ parts.length ∧ l+w ≤ successor then
    let start := successor-(l+w)
    let ledEnd := start+l
    some ⟨⟨start,successor⟩,⟨start,ledEnd⟩,
      ⟨start+size (parts.take emitted),ledEnd⟩,⟨ledEnd,ledEnd+w⟩⟩
  else none

theorem exact_partition (handled unread : List String) (body : String) (start : Nat) :
    fromParts (handled++unread) handled.length body
      (start+size handled+size unread+body.utf8ByteSize) =
    some ⟨⟨start,start+size handled+size unread+body.utf8ByteSize⟩,
      ⟨start,start+size handled+size unread⟩,
      ⟨start+size handled,start+size handled+size unread⟩,
      ⟨start+size handled+size unread,start+size handled+size unread+body.utf8ByteSize⟩⟩ := by
  have take : (handled ++ unread).take handled.length = handled := by simp
  have l : handled.length ≤ (handled++unread).length := by simp
  have fit : size (handled++unread)+body.utf8ByteSize ≤
      start+size handled+size unread+body.utf8ByteSize := by rw [size_append]; omega
  rw [fromParts, ite_eq_left ⟨l,fit⟩, take, size_append]
  have eq : start + size handled + size unread + body.utf8ByteSize -
    (size handled + size unread + body.utf8ByteSize) = start := by omega
  simp [Nat.add_assoc]

def slideRange (delta : Nat) (x : ByteRange) : ByteRange :=
  ⟨x.lo+delta,x.hi+delta⟩

def slide (delta : Nat) (x : Extent) : Extent :=
  ⟨slideRange delta x.physical,slideRange delta x.leading,
   slideRange delta x.remaining,slideRange delta x.payload⟩

/-- A source displacement of a well-formed already read Item preserves all
relative endpoints; an insufficient successor can instead become valid,
so success of the original subtraction is intentionally a premise. -/
theorem established_extent_slide (parts : List String) (n : Nat) (b : String)
    (origin d : Nat) (x : Extent)
    (read : fromParts parts n b origin = some x) :
    fromParts parts n b (origin+d) = some (slide d x) := by
  by_cases v : n ≤ parts.length ∧ size parts+b.utf8ByteSize ≤ origin
  · have v' : n ≤ parts.length ∧ size parts+b.utf8ByteSize ≤ origin+d :=
      ⟨v.1,by omega⟩
    rw [fromParts, ite_eq_left v, Option.some.injEq] at read
    subst x
    have sub : origin+d-(size parts+b.utf8ByteSize) =
        origin-(size parts+b.utf8ByteSize)+d := by omega
    rw [fromParts,ite_eq_left v',sub]
    simp [slide,slideRange,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  · simp [fromParts,v] at read

theorem recovered_width_from_unread (handled unread : List String) (body : String)
    (start : Nat) :
    (fromParts (handled++unread) handled.length body
      (start+size handled+size unread+body.utf8ByteSize)).map
      (fun x => x.remaining.hi-x.remaining.lo) = some (size unread) := by
  rw [exact_partition]
  simp

/-- Once one more physical part is emitted, physical, leading and payload
endpoints are identical. Only the start of the remaining subrange moves,
by the UTF-8 byte width of that part. -/
theorem emit_next_part (handled remaining : List String) (p body : String) (start : Nat) :
    let parts := handled ++ p :: remaining
    let s := start+size parts+body.utf8ByteSize
    ∃ before after,
      fromParts parts handled.length body s = some before ∧
      fromParts parts (handled.length+1) body s = some after ∧
      after.physical = before.physical ∧ after.leading = before.leading ∧
      after.payload = before.payload ∧ after.remaining.hi = before.remaining.hi ∧
      after.remaining.lo = before.remaining.lo + p.utf8ByteSize := by
  intro parts s
  have one : size (p::remaining) = p.utf8ByteSize+size remaining := by simp [size]
  have two : size (handled++[p]) = size handled + p.utf8ByteSize := by simp [size]
  have joined : (handled++[p]) ++ remaining = parts := by simp [parts]
  have n : (handled++[p]).length = handled.length+1 := by simp
  have s₁ : start+size handled+size (p::remaining)+body.utf8ByteSize = s := by
    simp [s,parts,size_append,Nat.add_assoc]
  have s₂ : start+size (handled++[p])+size remaining+body.utf8ByteSize = s := by
    simp [s,parts,size_append,one,two,Nat.add_assoc]
  have h₁ := exact_partition handled (p::remaining) body start
  have h₂ := exact_partition (handled++[p]) remaining body start
  rw [s₁] at h₁
  rw [n, s₂, joined] at h₂
  refine ⟨_,_,h₁,h₂,?_,?_,?_,?_,?_⟩ <;> simp [one,two,Nat.add_assoc]

theorem undersized_successor_not_a_zero_start (parts : List String) (n : Nat)
    (b : String) (origin : Nat) (under : origin < size parts+b.utf8ByteSize) :
    fromParts parts n b origin = none := by
  simp [fromParts,Nat.not_le.mpr under]

#print axioms size_append
#print axioms exact_partition
#print axioms established_extent_slide
#print axioms recovered_width_from_unread
#print axioms emit_next_part
#print axioms undersized_successor_not_a_zero_start

end Dots.I137.C666.Extent
