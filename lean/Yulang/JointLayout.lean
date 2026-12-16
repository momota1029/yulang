import Yulang.LineBreaking

namespace Yulang.Pagination

/-- Every line in a split paragraph has a neighbour in its page fragment.
This formulation lets an optimizer enforce Fragment as it emits each line. -/
def Neighbour (p : Span) (a b : Nat) : Prop :=
  ∀ i, p.1 ≤ i → i < p.2 → a ≤ i → i < b →
    (p.1 < i ∧ a < i) ∨ (i+1 < p.2 ∧ i+1 < b) ∨ (p.1 = i ∧ i+1 = p.2)

theorem neighbour_iff {p : Span} {a b : Nat} (hp : p.1 < p.2) (hab : a < b) :
    Neighbour p a b ↔ Fragment p a b := by
  constructor
  · intro h left right split
    have := h (max p.1 a) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro h i start last first finish
    have := h (by omega) (by omega)
    omega

end Yulang.Pagination
namespace Yulang.JointLayout
namespace Paths
variable {A : Type}
abbrev Graph (A : Type) := Nat → List (Nat × A)
abbrev Entry (A : Type) := Option (List A)
variable (edges : Graph A) (key : List A → List (List Nat))

inductive Legal : Nat → List A → Prop where
  | done : Legal 0 []
  | step {n m a xs} : m < n → (m,a) ∈ edges n → Legal m xs → Legal n (a :: xs)

def candidates (n : Nat) (rest : List (Entry A)) : List (List A) :=
  (edges n).filterMap fun (m,a) =>
    if m < n then rest[m]?.join.map (a :: ·) else none

def table : Nat → List (Entry A)
  | 0 => [some []]
  | n+1 =>
    let rest := table n
    rest ++ [(candidates edges (n+1) rest).minOn? key]

def Correct (n : Nat) (answer : Entry A) : Prop :=
  (∀ x ∈ answer, Legal edges n x) ∧
  (∀ y, Legal edges n y → ∃ x ∈ answer, key x ≤ key y)

variable (mono : ∀ a xs ys, key xs ≤ key ys → key (a :: xs) ≤ key (a :: ys))
include mono in
private theorem step (n : Nat) (rest : List (Entry A))
    (ih : ∀ m, m < n+1 → Correct edges key m rest[m]?.join) :
    Correct edges key (n+1) ((candidates edges (n+1) rest).minOn? key) := by
  constructor
  · intro xs h
    obtain ⟨⟨m,a⟩,hm,e⟩ := List.mem_filterMap.mp (List.minOn?_mem h)
    dsimp only at e
    split at e
    · rename_i lt
      obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .step lt hm ((ih m lt).1 _ hy)
    · contradiction
  · intro ys hy
    cases hy with
    | @step _ m a tail lt fit legal =>
      obtain ⟨xs,hxs,le⟩ := (ih m lt).2 tail legal
      have member : a :: xs ∈ candidates edges (n+1) rest := by
        refine List.mem_filterMap.mpr ⟨(m,a),fit,?_⟩
        simp [lt]; exact hxs
      exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem member),
        List.le_trans (List.apply_minOn_le_of_mem member) (mono a _ _ le)⟩

private theorem table_length (n : Nat) : (table edges key n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih]

include mono in
theorem table_correct (n : Nat) :
    ∀ m, m ≤ n → Correct edges key m (table edges key n)[m]?.join := by
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst m
    constructor
    · simp [table]
      exact .done
    · intro y hy
      cases hy with
      | done => simp [table]
      | step => omega
  | succ n ih =>
    intro m hm
    rw [table]
    by_cases lt : m < n+1
    · rw [List.getElem?_append_left (by rw [table_length]; omega)]
      exact ih m (by omega)
    · have : m = n+1 := by omega
      subst m
      rw [List.getElem?_append_right (by rw [table_length]; omega), table_length, Nat.sub_self]
      exact step edges key mono n _ (fun k hk => ih k (by omega))
end Paths

/-- An action records a legal line, with the next position counting
pieces remaining. A page break closes the page after this line. -/
structure Line where
  remaining : Nat
  page : Bool
  horizontal : Nat
  vertical : Nat
  deriving Repr

def score (xs : List Line) : List (List Nat) :=
  [[(xs.map (fun x => x.page.toNat)).sum, xs.length, (xs.map Line.horizontal).sum,
    (xs.map Line.vertical).sum], xs.map Line.remaining, xs.map (fun x => x.page.toNat)]

theorem score_mono (a : Line) (xs ys : List Line) (h : score xs ≤ score ys) :
    score (a :: xs) ≤ score (a :: ys) := by
  simp only [score, List.map_cons, List.sum_cons, List.length_cons,
    List.cons_le_cons_iff, List.cons_lt_cons_iff, List.cons.injEq, List.lt_irrefl,
    Nat.lt_irrefl, false_or, true_and, and_true] at h ⊢
  simp only [Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff,Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff]
  exact h

/-- Distribute at most one eighth of an em per expandable gap, in
integer font units. The first remainder gaps get one extra unit. -/
def budget (slack em gaps : Nat) := min slack (gaps * (em / 8))

theorem distribute (slack em gaps : Nat) :
    let b := budget slack em gaps
    b % gaps + gaps * (b / gaps) = b ∧ b ≤ slack ∧
    ∀ i, i < gaps → b / gaps + (if i < b % gaps then 1 else 0) ≤ em / 8 := by
  intro b
  have h : b ≤ gaps * (em / 8) := Nat.min_le_right _ _
  refine ⟨Nat.mod_add_div _ _,Nat.min_le_left _ _,?_⟩
  intro i hi
  have eq := Nat.mod_add_div b gaps
  by_cases e : em / 8 ≤ b / gaps
  · have := Nat.mul_le_mul_left gaps e
    have le := Nat.le_of_mul_le_mul_left
      (show gaps * (b / gaps) ≤ gaps * (em / 8) by omega) (show 0 < gaps by omega)
    split <;> omega
  · split <;> omega

/-- Piece boundaries within a paragraph and between paragraphs are distinct.
Only the latter waive the horizontal penalty. -/
structure Part where
  piece : LineBreaking.Piece
  last : Bool
  join : Nat := 0

structure Paper where
  width : Nat
  rows : Nat
  parts : List Part

namespace Paper
def ofParagraphs (width rows : Nat) (ps : List (List LineBreaking.Piece)) : Paper :=
  ⟨width,rows,ps.flatMap fun xs => xs.zipIdx.map fun (x,i) => ⟨x,i+1 = xs.length,0⟩⟩

variable (p : Paper)

/-- Zero means finished. Other states count remaining pieces and occupied rows. -/
def state (n used : Nat) := if n = 0 then 0 else (n-1)*p.rows + used + 1

def edges (s : Nat) : List (Nat × Line) := Id.run do
  let n := (s-1) / p.rows + 1
  let used := (s-1) % p.rows
  let i := p.parts.length - n
  let first := i == 0 || p.parts[i-1]?.any (·.last)
  return (List.range n).flatMap fun m => Id.run do
    let run := (p.parts.drop i).take (n-m)
    let last := run.getLast?.any (·.last)
    let width := LineBreaking.Paragraph.width (run.map Part.piece) - (run.tail.map Part.join).sum
    if p.rows == 0 || width > p.width || run.dropLast.any (fun r => r.last || r.piece.hard) then return []
    return [false,true].filterMap fun page =>
      let prev := !first && used > 0
      let next := !last && !page
      if (prev || next || (first && last)) &&
          (page || (used+1 < p.rows && m > 0)) then
        some (p.state m (if page then 0 else used+1),
          ⟨m,page,if last then 0 else (p.width-width)^2,
           if page then (p.rows-(used+1))^2 else 0⟩)
      else none

def start := p.state p.parts.length 0
def solve := (Paths.table p.edges score p.start)[p.start]?.join

/-- Soundness and global optimality among paths of legal line transitions. -/
theorem correct : Paths.Correct p.edges score p.start p.solve :=
  Paths.table_correct p.edges score score_mono p.start p.start (Nat.le_refl _)

theorem impossible : p.solve = none ↔ ¬ ∃ xs, Paths.Legal p.edges p.start xs := by
  constructor
  · rintro e ⟨xs,h⟩
    obtain ⟨_,mem,_⟩ := p.correct.2 _ h
    simp [e] at mem
  · intro h
    cases e : p.solve with
    | none => rfl
    | some xs => exact False.elim (h ⟨_,p.correct.1 xs e⟩)

end Paper
end Yulang.JointLayout
