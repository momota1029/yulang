import Std

/- Depths of paths to ONE endpoint (formal and reader state, or leaf site).
   The finite table has one such entry per endpoint. The specification
   quantifies over all paths, including every arm of a choice. -/
namespace Reach

abbrev Depths := Nat → Prop
abbrev Cell := Option (Nat × Nat)

def tracks (s : Depths) : Cell → Prop
  | none => ∀ n, ¬s n
  | some (lo, hi) => s lo ∧ s hi ∧ ∀ n, s n → lo ≤ n ∧ n ≤ hi

def merge : Cell → Cell → Cell
  | none, b => b
  | a, none => a
  | some (l, h), some (u, v) => some (min l u, max h v)

def add : Cell → Cell → Cell
  | some (l, h), some (u, v) => some (l + u, h + v)
  | _, _ => none

def either (s t : Depths) : Depths := fun n => s n ∨ t n
def thenDo (s t : Depths) : Depths := fun n => ∃ i j, s i ∧ t j ∧ n = i + j

variable {s t : Depths} {a b : Cell}

theorem one (n : Nat) : tracks (fun x => x = n) (some (n, n)) := by
  simp [tracks]

theorem branch (x : tracks s a) (y : tracks t b) : tracks (either s t) (merge a b) := by
  cases a with
  | none => simp [merge, tracks, either, show ∀ n, ¬s n from x] at y ⊢; exact y
  | some a =>
    obtain ⟨l,h⟩ := a
    cases b with
    | none => simp [merge, tracks, either, show ∀ n, ¬t n from y] at x ⊢; exact x
    | some b =>
      obtain ⟨u,v⟩ := b
      obtain ⟨sl,sh,hs⟩ := x
      obtain ⟨tu,tv,ht⟩ := y
      refine ⟨?_, ?_, ?_⟩
      · rcases Nat.le_total l u with h | h
        · exact Or.inl (by simpa [Nat.min_eq_left h] using sl)
        · exact Or.inr (by simpa [Nat.min_eq_right h] using tu)
      · rcases Nat.le_total h v with h' | h'
        · exact Or.inr (by simpa [Nat.max_eq_right h'] using tv)
        · exact Or.inl (by simpa [Nat.max_eq_left h'] using sh)
      · rintro n (hn | hn)
        · have := hs n hn
          omega
        · have := ht n hn
          omega

theorem substitute (x : tracks s a) (y : tracks t b) :
    tracks (thenDo s t) (add a b) := by
  cases a with
  | none =>
    rintro n ⟨i,j,hi,_,_⟩
    exact x i hi
  | some a =>
    obtain ⟨l,h⟩ := a
    cases b with
    | none =>
      rintro n ⟨i,j,_,hj,_⟩
      exact y j hj
    | some b =>
      obtain ⟨u,v⟩ := b
      obtain ⟨sl,sh,hs⟩ := x
      obtain ⟨tu,tv,ht⟩ := y
      refine ⟨⟨l,u,sl,tu,rfl⟩, ⟨h,v,sh,tv,rfl⟩, ?_⟩
      rintro n ⟨i,j,hi,hj,rfl⟩
      have := hs i hi
      have := ht j hj
      omega

def atDepth (d : Nat) : Cell → Prop
  | none => True
  | some (lo, hi) => lo = d ∧ hi = d

theorem exactDepth (x : tracks s a) (d : Nat) :
    atDepth d a ↔ ∀ n, s n → n = d := by
  cases a with
  | none => exact ⟨fun _ n hn => False.elim (x n hn), fun _ => trivial⟩
  | some a =>
    obtain ⟨l,h⟩ := a
    obtain ⟨sl,sh,hs⟩ := x
    constructor
    · rintro ⟨rfl,rfl⟩ n hn
      exact Nat.le_antisymm (hs n hn).2 (hs n hn).1
    · exact fun he => ⟨he _ sl, he _ sh⟩

theorem reached (x : tracks s a) : a ≠ none ↔ ∃ n, s n := by
  cases a with
  | none => exact ⟨fun h => absurd rfl h, fun ⟨n,hn⟩ => False.elim (x n hn)⟩
  | some a => exact ⟨fun _ => ⟨a.1, x.1⟩, fun _ => nofun⟩

-- A call sums the prefix and suffix lengths through each intermediate
-- (argument, state) and unions all witnesses. A constant bypasses the
-- actuals by a transition of length zero to itself.
variable {I J : Type}

def paths (left : I → Depths) (right : I → J → Depths) (j : J) : List I → Depths
  | [] => fun _ => False
  | i :: is => either (thenDo (left i) (right i j)) (paths left right j is)

def dot (left : I → Cell) (right : I → J → Cell) (j : J) : List I → Cell
  | [] => none
  | i :: is => merge (add (left i) (right i j)) (dot left right j is)

theorem call {p : I → Depths} {q : I → J → Depths}
    {P : I → Cell} {Q : I → J → Cell}
    (hp : ∀ i, tracks (p i) (P i)) (hq : ∀ i j, tracks (q i j) (Q i j))
    (j : J) (via : List I) :
    tracks (paths p q j via) (dot P Q j via) := by
  induction via with
  | nil => exact fun _ h => h
  | cons i is ih => exact branch (substitute (hp i) (hq i j)) ih

-- Only deliver endpoints when the requested length is exact and no
-- endpoint reports a missing key. Existing checks on the whole
-- expression remain independent of this output question.
theorem query {p : J → Depths} {P : J → Cell}
    (hp : ∀ j, tracks (p j) (P j)) (ok : J → Prop) (d : Nat) :
    (∀ j, atDepth d (P j) ∧ (P j ≠ none → ok j)) ↔
    ∀ j n, p j n → n = d ∧ ok j := by
  constructor
  · intro h j n hn
    exact ⟨(exactDepth (hp j) d).mp (h j).1 n hn,
      (h j).2 ((reached (hp j)).mpr ⟨n, hn⟩)⟩
  · intro h j
    refine ⟨(exactDepth (hp j) d).mpr fun n hn => (h j n hn).1, ?_⟩
    intro somePath
    obtain ⟨n,hn⟩ := (reached (hp j)).mp somePath
    exact (h j n hn).2

#print axioms call
#print axioms query
#print axioms one
#print axioms branch
#print axioms substitute
#print axioms exactDepth
#print axioms reached
end Reach
