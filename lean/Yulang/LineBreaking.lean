import Yulang.Pagination

/-! Fixed columns after measuring a paragraph. Each piece ends at one
permitted break. A position counts pieces remaining, so a smaller next
position places more of the source on the first line. -/
namespace Yulang.LineBreaking

structure Piece where
  body : Nat
  spaces : Nat := 0
  hard : Bool := false
  deriving Repr

structure Paragraph where
  columns : Nat
  pieces : List Piece

namespace Paragraph
variable (p : Paragraph)

def size := p.pieces.length

def segment (n m : Nat) := (p.pieces.drop (p.size - n)).take (n - m)

def width (xs : List Piece) :=
  (xs.map (fun x => x.body + x.spaces)).sum - (xs.getLast?.map Piece.spaces).getD 0

def Fits (n m : Nat) : Prop :=
  width (p.segment n m) ≤ p.columns ∧
  ((p.segment n m).dropLast.all (fun x => !x.hard)) = true

instance (n m : Nat) : Decidable (p.Fits n m) := by unfold Fits; infer_instance

inductive Legal : Nat → List Nat → Prop where
  | done : Legal 0 []
  | line {n m tail} : m < n → p.Fits n m → Legal m tail → Legal n (m :: tail)

def penalty (n m : Nat) :=
  if m = 0 then 0 else (p.columns - width (p.segment n m))^2

def cost : Nat → List Nat → Nat
  | _, [] => 0
  | n, m :: tail => p.penalty n m + cost m tail

def key (n : Nat) (xs : List Nat) := xs.length :: p.cost n xs :: xs

theorem prefix_mono (n m : Nat) {xs ys} (h : p.key m xs ≤ p.key m ys) :
    p.key n (m :: xs) ≤ p.key n (m :: ys) := by
  simp only [key, cost, List.length_cons, List.cons_le_cons_iff] at h ⊢
  rcases h with l | ⟨l, v | ⟨v,t⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega,.inr ⟨by omega,.inr ⟨trivial,t⟩⟩⟩

abbrev Entry := Option (List Nat)

def candidates (n : Nat) (rest : List Entry) : List (List Nat) :=
  (List.range n).filterMap fun m =>
    if p.Fits n m then rest[m]?.join.map (m :: ·) else none

def table : Nat → List Entry
  | 0 => [some []]
  | n+1 =>
    let rest := table n
    rest ++ [(p.candidates (n+1) rest).minOn? (p.key (n+1))]

def solve : Entry := (p.table p.size)[p.size]?.join

def Correct (n : Nat) (answer : Entry) : Prop :=
  (∀ x ∈ answer, p.Legal n x) ∧
  (∀ y, p.Legal n y → ∃ x ∈ answer, p.key n x ≤ p.key n y)

private theorem step (n : Nat) (rest : List Entry)
    (ih : ∀ m, m < n+1 → p.Correct m rest[m]?.join) :
    p.Correct (n+1) ((p.candidates (n+1) rest).minOn? (p.key (n+1))) := by
  constructor
  · intro xs h
    obtain ⟨m,hm,e⟩ := List.mem_filterMap.mp (List.minOn?_mem h)
    have lt := List.mem_range.mp hm
    split at e
    · obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .line lt (by assumption) ((ih m lt).1 _ hy)
    · contradiction
  · intro ys hy
    cases hy with
    | @line _ m tail lt fit legal =>
      obtain ⟨xs,hxs,le⟩ := (ih m lt).2 tail legal
      have member : m :: xs ∈ p.candidates (n+1) rest := by
        refine List.mem_filterMap.mpr ⟨m,List.mem_range.mpr lt,?_⟩
        rw [ite_eq_left fit]
        exact Option.map_eq_some_iff.mpr ⟨_,hxs,rfl⟩
      exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem member),
        List.le_trans (List.apply_minOn_le_of_mem member) (p.prefix_mono _ _ le)⟩

private theorem table_length (n : Nat) : (p.table n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih]

private theorem table_correct (n : Nat) :
    ∀ m, m ≤ n → p.Correct m (p.table n)[m]?.join := by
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
      | line => omega
  | succ n ih =>
    intro m hm
    rw [table]
    by_cases lt : m < n+1
    · rw [List.getElem?_append_left (by rw [table_length]; omega)]
      exact ih m (by omega)
    · have : m = n+1 := by omega
      subst m
      rw [List.getElem?_append_right (by rw [table_length]; omega), table_length, Nat.sub_self]
      exact p.step n _ (fun k hk => ih k (by omega))

theorem correct : p.Correct p.size p.solve := p.table_correct _ _ (Nat.le_refl _)

def Optimal (xs : List Nat) : Prop :=
  p.Legal p.size xs ∧ ∀ ys, p.Legal p.size ys → p.key p.size xs ≤ p.key p.size ys

theorem optimal {xs} : p.solve = some xs ↔ p.Optimal xs := by
  constructor
  · intro eq
    simpa [Correct, Optimal, eq] using p.correct
  · rintro ⟨legal,le⟩
    obtain ⟨ys,hy,h⟩ := p.correct.2 _ legal
    have eq := List.le_antisymm h (le ys (p.correct.1 _ hy))
    have : ys = xs := (List.cons.inj (List.cons.inj eq).2).2
    exact this ▸ (show p.solve = some ys from hy)

theorem impossible : p.solve = none ↔ ¬ ∃ xs, p.Legal p.size xs := by
  constructor
  · rintro h ⟨xs,ok⟩
    obtain ⟨_,hm,_⟩ := p.correct.2 _ ok
    simp [h] at hm
  · intro h
    cases e : p.solve with
    | none => rfl
    | some xs => exact False.elim (h ⟨_,(p.optimal.mp e).1⟩)

end Paragraph

abbrev Lines := List (List Nat)

inductive Wrapped : List Paragraph → Lines → Prop where
  | nil : Wrapped [] []
  | cons {p ps xs xss} : Paragraph.Optimal p xs → Wrapped ps xss →
      Wrapped (p :: ps) (xs :: xss)

def wrap : List Paragraph → Option Lines
  | [] => some []
  | p :: ps => p.solve.bind fun xs => (wrap ps).map (xs :: ·)

theorem wrap_iff {ps xss} : wrap ps = some xss ↔ Wrapped ps xss := by
  constructor
  · induction ps generalizing xss with
    | nil => simp [wrap]; rintro rfl; exact .nil
    | cons p ps ih =>
      intro h
      obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,hys,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cons (p.optimal.mp hxs) (ih hys)
  · intro h
    induction h with
    | nil => rfl
    | @cons p _ _ _ opt _ ih => simp [wrap, p.optimal.mpr opt, ih]

def document (height : Nat) (xss : Lines) : Pagination.Document :=
  ⟨height,xss.map List.length⟩

def layout (height : Nat) (ps : List Paragraph) : Option (Lines × List Nat) :=
  (wrap ps).bind fun xss => (document height xss).solve.map (xss, ·)

/-- Pages are optimized only after fixing every paragraph's line breaks. -/
theorem layout_iff {height ps xss pages} :
    layout height ps = some (xss,pages) ↔
      Wrapped ps xss ∧ (document height xss).Legal 0 pages ∧
      ∀ ys, (document height xss).Legal 0 ys →
        (document height xss).key pages ≤ (document height xss).key ys := by
  constructor
  · intro h
    obtain ⟨xs,hxs,e⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hys,eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact ⟨wrap_iff.mp hxs, (document _ _).optimal hys⟩
  · rintro ⟨hw,hp,le⟩
    let d := document height xss
    obtain ⟨xs,hxs,_⟩ := d.correct.2 _ hp
    have eq := d.unique hxs hp le
    subst xs
    exact Option.bind_eq_some_iff.mpr ⟨_,wrap_iff.mpr hw,
      Option.map_eq_some_iff.mpr ⟨_,hxs,rfl⟩⟩

theorem impossible {height ps} : layout height ps = none ↔
    ¬ ∃ xss pages, Wrapped ps xss ∧ (document height xss).Legal 0 pages := by
  constructor
  · rintro h ⟨xss,pages,hw,hp⟩
    have no : (document height xss).solve = none := by
      simpa [layout,wrap_iff.mpr hw] using h
    exact (document _ _).impossible.mp no ⟨_,hp⟩
  · intro h
    cases e : layout height ps with
    | none => rfl
    | some pair =>
      obtain ⟨xss,pages⟩ := pair
      obtain ⟨hw,hp,_⟩ := layout_iff.mp e
      exact False.elim (h ⟨_,_,hw,hp⟩)

example : (Paragraph.mk 8 (List.replicate 5 {body := 2})).solve = some [1,0] := by decide
example : layout 2 [⟨4,List.replicate 6 {body := 2}⟩] = none := by decide

end Yulang.LineBreaking
