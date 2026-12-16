import Std

/-! Fixed unit-height lines after Yumark rendering. Offsets count lines
already placed. A paragraph and a page occupy half-open intervals. -/
namespace Yulang.Pagination

abbrev Span := Nat × Nat

def spans (a : Nat) : List Nat → List Span
  | [] => []
  | n :: ns => (a, a+n) :: spans (a+n) ns

/-- Every nonempty intersection with a split paragraph has at least two
lines. An unsplit paragraph of one line is legal. -/
def Fragment (p : Span) (i j : Nat) : Prop :=
  i < p.2 → p.1 < j → (p.1 < i ∨ j < p.2) → max p.1 i + 2 ≤ min p.2 j

def Inside (ps : List Span) (i : Nat) : Prop :=
  ∃ p ∈ ps, p.1 < i ∧ i < p.2

instance (ps : List Span) (i : Nat) : Decidable (Inside ps i) := by
  unfold Inside
  infer_instance

/-- The executable check inspects only the two edges of the page. -/
def Edges (ps : List Span) (i j : Nat) : Prop :=
  (Inside ps i → i+1 < j ∧ Inside ps (i+1)) ∧
  (Inside ps j → i+1 < j ∧ Inside ps (j-1))

instance (ps : List Span) (i j : Nat) : Decidable (Edges ps i j) := by
  unfold Edges
  infer_instance

private theorem start_le {a ns p} (h : p ∈ spans a ns) : a ≤ p.1 := by
  induction ns generalizing a with
  | nil => simp [spans] at h
  | cons n ns ih =>
    simp only [spans, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

private theorem separate {a ns p q} (hp : p ∈ spans a ns) (hq : q ∈ spans a ns) :
    p = q ∨ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  induction ns generalizing a with
  | nil => simp [spans] at hp
  | cons n ns ih =>
    simp only [spans, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact .inl rfl
    · exact .inr (.inl (start_le hq))
    · exact .inr (.inr (start_le hp))
    · exact ih hp hq

theorem edges_iff (ns : List Nat) {i j : Nat} (lt : i < j) :
    Edges (spans 0 ns) i j ↔ ∀ p ∈ spans 0 ns, Fragment p i j := by
  constructor
  · rintro ⟨left,right⟩ p hp hi hj split
    rcases split with h | h
    · obtain ⟨len,q,hq,qa,qb⟩ := left ⟨p,hp,h,hi⟩
      rcases separate hp hq with rfl | _ | _ <;> omega
    · obtain ⟨len,q,hq,qa,qb⟩ := right ⟨p,hp,hj,h⟩
      rcases separate hp hq with rfl | _ | _ <;> omega
  · intro ok
    constructor
    · rintro ⟨p,hp,ha,hb⟩
      have := ok p hp hb (by omega) (.inl ha)
      exact ⟨by omega,p,hp,by omega,by omega⟩
    · rintro ⟨p,hp,ha,hb⟩
      have := ok p hp (by omega) ha (.inr hb)
      exact ⟨by omega,p,hp,by omega,by omega⟩

structure Document where
  capacity : Nat
  paragraphs : List Nat

namespace Document
variable (d : Document)

def total := d.paragraphs.sum

/-- The specification quantifies over every paragraph on every page. -/
inductive Legal : Nat → List Nat → Prop where
  | done : Legal d.total []
  | page {i n tail} : 0 < n → n ≤ d.capacity → i+n ≤ d.total →
      (∀ p ∈ spans 0 d.paragraphs, Fragment p i (i+n)) →
      Legal (i+n) tail → Legal i (n :: tail)

def cost : List Nat → Nat
  | [] => 0
  | n :: ns => (d.capacity - n)^2 + cost ns

/-- The final coordinates prefer smaller unused heights on earlier pages. -/
def key (xs : List Nat) : List Nat :=
  xs.length :: d.cost xs :: xs.map (d.capacity - ·)

theorem prefix_mono (n : Nat) {xs ys : List Nat} (h : d.key xs ≤ d.key ys) :
    d.key (n :: xs) ≤ d.key (n :: ys) := by
  simp only [key, cost, List.length_cons, List.map_cons, List.cons_le_cons_iff] at h ⊢
  rcases h with l | ⟨l, v | ⟨v,t⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega,.inr ⟨trivial,t⟩⟩⟩

abbrev Entry := Option (List Nat)

def best : List (List Nat) → Entry
  | [] => none
  | x :: xs =>
    match best xs with
    | none => some x
    | some y => if d.key x ≤ d.key y then some x else some y

private theorem best_spec (xs : List (List Nat)) :
    (∀ x ∈ d.best xs, x ∈ xs) ∧
    (∀ y ∈ xs, ∃ x ∈ d.best xs, d.key x ≤ d.key y) := by
  induction xs with
  | nil => simp [best]
  | cons a as ih =>
    obtain ⟨mem,le⟩ := ih
    simp only [best]
    cases e : d.best as with
    | none =>
      rw [e] at le
      simp at le
      simp [le]
    | some b =>
      rw [e] at mem le
      simp at mem le
      by_cases h : d.key a ≤ d.key b
      · simp [h]
        exact fun y hy => List.le_trans h (le y hy)
      · have ba := (List.le_total (d.key a) (d.key b)).resolve_left h
        simp [h, mem, ba]
        exact le

/-- At position i the tail table starts at i+1. Only positive page
lengths are examined, and every continuation has already been computed. -/
def candidates (i : Nat) (rest : List Entry) : List (List Nat) :=
  (List.range (min d.capacity (d.total - i))).filterMap fun k =>
    if Edges (spans 0 d.paragraphs) i (i+(k+1)) then
      rest[k]?.join.map ((k+1) :: ·)
    else none

def table : Nat → List Entry
  | 0 => [some []]
  | n+1 =>
    let rest := table n
    d.best (d.candidates (d.total - (n+1)) rest) :: rest

def solve : Entry := (d.table d.total).head?.join

def Correct (i : Nat) (answer : Entry) : Prop :=
  (∀ x ∈ answer, d.Legal i x) ∧
  (∀ y, d.Legal i y → ∃ x ∈ answer, d.key x ≤ d.key y)

private theorem step (i : Nat) (hi : i < d.total) (rest : List Entry)
    (ih : ∀ k, k < d.total - i → d.Correct (i+(k+1)) rest[k]?.join) :
    d.Correct i (d.best (d.candidates i rest)) := by
  obtain ⟨mem,lower⟩ := d.best_spec (d.candidates i rest)
  constructor
  · intro x hx
    obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp (mem x hx)
    have bound := List.mem_range.mp hk
    split at eq
    · rename_i edges
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact .page (by omega) (by omega) (by omega)
        ((edges_iff _ (by omega)).mp edges) ((ih k (by omega)).1 tail ht)
    · contradiction
  · intro y hy
    cases hy with
    | done => omega
    | @page _ n tail pos fits stop fragments ok =>
      cases n with
      | zero => omega
      | succ k =>
        obtain ⟨x,hx,cheap⟩ := (ih k (by omega)).2 tail ok
        have member : (k+1)::x ∈ d.candidates i rest := by
          refine List.mem_filterMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
          rw [ite_eq_left ((edges_iff _ (by omega)).mpr fragments)]
          exact Option.map_eq_some_iff.mpr ⟨x,hx,rfl⟩
        obtain ⟨z,hz,h⟩ := lower _ member
        exact ⟨z,hz,List.le_trans h (d.prefix_mono _ cheap)⟩

private theorem table_correct (n : Nat) (hn : n ≤ d.total) :
    ∀ k, k ≤ n → d.Correct (d.total - n + k) (d.table n)[k]?.join := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    simp only [table, Nat.sub_zero, Nat.add_zero]
    constructor
    · simp
      exact .done
    · intro y hy
      cases hy with
      | done => simp
      | page => omega
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, table, List.getElem?_cons_zero, Option.join_some]
      apply d.step _ (by omega)
      intro k hk
      rw [show d.total - (n+1) + (k+1) = d.total - n + k by omega]
      exact ih (by omega) k (by omega)
    | succ k =>
      rw [table, List.getElem?_cons_succ, show d.total - (n+1) + (k+1) = d.total - n + k by omega]
      exact ih (by omega) k (by omega)

theorem correct : d.Correct 0 d.solve := by
  simpa [solve, List.head?_eq_getElem?] using d.table_correct d.total (by omega) 0 (by omega)

theorem optimal {xs} (h : d.solve = some xs) :
    d.Legal 0 xs ∧ ∀ ys, d.Legal 0 ys → d.key xs ≤ d.key ys := by
  have ok := d.correct
  simpa [Correct,h] using ok

theorem impossible : d.solve = none ↔ ¬ ∃ xs, d.Legal 0 xs := by
  constructor
  · rintro h ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := d.correct.2 x hx
    simp [h] at hy
  · intro h
    cases e : d.solve with
    | none => rfl
    | some x => exact False.elim (h ⟨x,(d.optimal e).1⟩)

/-- A table has one continuation per first-page length. For different
lengths the first three coordinates suffice to choose between candidates. -/
theorem compare_pages {n m : Nat} (hn : n ≤ d.capacity) (hm : m ≤ d.capacity)
    (different : n ≠ m) (xs ys : List Nat) :
    d.key (n :: xs) ≤ d.key (m :: ys) ↔
      xs.length < ys.length ∨ (xs.length = ys.length ∧
        (d.cost (n :: xs) < d.cost (m :: ys) ∨
          (d.cost (n :: xs) = d.cost (m :: ys) ∧ m < n))) := by
  simp only [key, List.length_cons, List.map_cons, List.cons_le_cons_iff]
  omega

theorem consumes {i xs} (h : d.Legal i xs) : i + xs.sum = d.total := by
  induction h with
  | done => simp
  | page _ _ _ _ _ ih => rw [List.sum_cons]; omega

private theorem lengths_unique {i xs ys} (hx : d.Legal i xs) (hy : d.Legal i ys)
    (eq : xs.map (d.capacity - ·) = ys.map (d.capacity - ·)) : xs = ys := by
  induction hx generalizing ys with
  | done => simpa using eq
  | @page i n tail _ cap _ _ _ ih =>
    cases hy with
    | done => simp at eq
    | @page _ m rest _ cap' _ _ hr =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have : n = m := by omega
      subst m
      rw [ih hr eq.2]

theorem unique {xs ys} (h : d.solve = some xs) (hy : d.Legal 0 ys)
    (min : ∀ zs, d.Legal 0 zs → d.key ys ≤ d.key zs) : xs = ys := by
  obtain ⟨ok,le⟩ := d.optimal h
  have eq := List.le_antisymm (le ys hy) (min xs ok)
  simp only [key, List.cons.injEq] at eq
  exact d.lengths_unique ok hy eq.2.2

example : (Document.mk 6 [3,4,6]).solve = some [5,4,4] := by decide
example : (Document.mk 4 [5]).solve = some [3,2] := by decide
example : (Document.mk 2 [3]).solve = none := by decide

end Document
end Yulang.Pagination
