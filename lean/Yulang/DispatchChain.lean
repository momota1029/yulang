import Yulang.RustPacked

/-!
# Transport between applications of compiled schemes

A sparse bundle is an ordered sequence, *not* a map. Occurrences of the
same target must all contribute. We state the specification by membership
at a port, prove the equivalence of an array updated in order, and compose
it with the packed worklist. No restriction on the number of origins of a
port, their order, or aliasing of slots is needed.
-/
namespace Yulang.UnifiedInference.DispatchChain

open Fresh (Base)
open AssociatedBounds (Query atom Admissible)
open SccProjection (Bounded)
open SccProjection.Packed (Word read)
open DispatchRepresentation (Wider)
open DispatchTransport (Meaning Info Data Models Links transport Valid Exact
  Bits Correct plus localInfo body EmptyInfo)
open PackedDispatch (decode pack lookup)

variable {ι : Type} {cap : ι → Base} {m n : Nat} {M : Meaning ι}

abbrev Parcel := List (Nat × Word)

def atTarget (i : Nat) : Parcel → Word
  | [] => 0
  | (j,w)::xs => if j = i then w ||| atTarget i xs else atTarget i xs

def put (a : Array Word) (x : Nat × Word) := a.modify x.1 (· ||| x.2)

def receive (n : Nat) (direct carried : Parcel) :=
  carried.foldl put (direct.foldl put (Array.replicate n 0))

theorem put_read (xs : Parcel) (a : Array Word) {i : Nat} (hi : i < a.size) :
    read (xs.foldl put a) i = read a i ||| atTarget i xs := by
  induction xs generalizing a with
  | nil => simp [atTarget]
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    rw [List.foldl_cons,ih _ (by simpa [put] using hi),atTarget]
    by_cases h : j = i
    · subst j
      simp [SccProjection.Packed.read,put,Array.getElem_modify,hi,BitVec.or_assoc]
    · simp [SccProjection.Packed.read,put,Array.getElem?_modify,h]

theorem at_append (xs ys : Parcel) (i : Nat) :
    atTarget i (xs ++ ys) = atTarget i xs ||| atTarget i ys := by
  induction xs with
  | nil => simp [atTarget]
  | cons x xs ih =>
    cases x
    simp only [List.cons_append,atTarget,ih]
    split <;> simp only [BitVec.or_assoc]

theorem receive_at {i : Nat} (hi : i < n) (direct carried : Parcel) :
    read (receive n direct carried) i = atTarget i direct ||| atTarget i carried := by
  rw [receive,←List.foldl_append,put_read _ _ (by simpa using hi),at_append]
  simp [SccProjection.Packed.read,hi]

def MeaningOf (cap : ι → Base) (n : Nat) (M : Meaning ι) (xs : Parcel) :=
  Models cap n M fun i => decode (atTarget i xs)

theorem receive_correct {xs ys : Parcel} {N : Meaning ι}
    (x : MeaningOf cap n M xs) (y : MeaningOf cap n N ys) :
    Models cap n (DispatchTransport.union M N)
      fun i => decode (read (receive n xs ys) i) := by
  intro i hi b w
  dsimp only
  rw [receive_at hi,PackedDispatch.merge]
  exact (x i hi b w).plus (y i hi b w)

/-- Concrete arguments contribute their static upper tags. Repeated
names, or two names at a shared argument port, do not overwrite. -/
abbrev Inputs := List (Nat × Base)

def tags (xs : Inputs) : Meaning ι := fun i _ t =>
  ∃ b, (i,b) ∈ xs ∧ (atom b).Has t

def exact (b : Base) : Word :=
  let bits := fun k => (⟨DispatchRepresentation.contains (atom b) k,
    DispatchRepresentation.exceeds (atom b) k⟩ : Bits)
  pack (bits .float) (bits .rat)

def direct (xs : Inputs) : Parcel := xs.map fun x => (x.1, exact x.2)

theorem at_tag (b : Base) {k : Base} (w : Wider k) :
    Correct cap k (localInfo (.fixed (atom b))) (decode (exact b) k) := by
  rw [exact]
  rcases w with rfl | rfl
  · rw [(PackedDispatch.unpack _ _).1]
    exact DispatchTransport.producer cap (.fixed (atom b)) _
  · rw [(PackedDispatch.unpack _ _).2]
    exact DispatchTransport.producer cap (.fixed (atom b)) _

theorem direct_correct (xs : Inputs) : MeaningOf cap n (tags xs) (direct xs) := by
  intro i _ k w
  dsimp only
  induction xs with
  | nil =>
    have none : tags (ι := ι) [] i = EmptyInfo := by funext ξ t; simp [tags, EmptyInfo]
    rw [none]
    simpa [direct,atTarget,decode,DispatchTransport.zero] using
      (DispatchTransport.empty (cap := cap) (b := k))
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    rw [show direct ((j,b)::xs) = (j,exact b)::direct xs by rfl,atTarget]
    by_cases eq : j = i
    · subst j
      have split : tags (ι := ι) ((i,b)::xs) i =
          plus (localInfo (.fixed (atom b))) (tags xs i) := by
        funext ξ t
        simp [tags,plus,localInfo,AssociatedBounds.Source.atChoice,or_and_right,exists_or]
      rw [split,ite_eq_left rfl,PackedDispatch.merge]
      exact (at_tag b w).plus ih
    · have skip : tags (ι := ι) ((j,b)::xs) i = tags xs i := by
        funext ξ t
        simp [tags,Ne.symm eq]
      rw [skip,ite_eq_right eq]
      exact ih

/-- Send the entire word when it contains even a single exclusion.
Testing whether a key can be chosen here would be unsound. -/
def transmit (wire : Links) (words : Nat → Word) : Parcel :=
  wire.filterMap fun (j,i) => if words j = 0 then none else some (i,words j)

theorem transmitted (wire : Links) (words : Nat → Word) (i j d : Nat) :
    atTarget i (transmit ((j,d)::wire) words) =
      if d = i then words j ||| atTarget i (transmit wire words)
      else atTarget i (transmit wire words) := by
  by_cases h : words j = 0
  · simp [transmit, h]
  · simp only [transmit, List.filterMap_cons, ite_eq_right h, atTarget]

theorem transmit_correct {wire : Links} {words : Nat → Word}
    (ok : Valid m n wire) (h : Models cap m M fun j => decode (words j)) :
    MeaningOf cap n (transport wire M) (transmit wire words) := by
  intro i _ k w
  dsimp only
  induction wire with
  | nil =>
    have none : transport [] M i = EmptyInfo := by funext ξ t; simp [transport, EmptyInfo]
    rw [none]
    simpa [transmit,atTarget,decode,DispatchTransport.zero] using
      (DispatchTransport.empty (cap := cap) (b := k))
  | cons x wire ih =>
    obtain ⟨j,d⟩ := x
    specialize ih (fun l e => ok l (List.mem_cons_of_mem _ e))
    rw [transmitted]
    by_cases eq : d = i
    · subst d
      have split : transport ((j,i)::wire) M i = plus (M j) (transport wire M i) := by
        funext ξ t
        simp [transport,plus,or_and_right,exists_or]
      rw [split,ite_eq_left rfl,PackedDispatch.merge]
      exact (h j (ok _ List.mem_cons_self).1 k w).plus ih
    · have skip : transport ((j,d)::wire) M i = transport wire M i := by
        funext ξ t
        simp [transport,Ne.symm eq]
      rw [skip,ite_eq_right eq]
      exact ih

end Yulang.UnifiedInference.DispatchChain
