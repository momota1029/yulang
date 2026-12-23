import Std

/-! Streaming QR. Interpret a row by its entries on the columns in
    use. The bounds and physical layout are checked separately. The
    rotation may include rounding, signed zero, or exceptional values. -/
namespace Yulang.BlockQR

variable {A : Type}
abbrev Row (A : Type) := Nat → A
abbrev Turn (A : Type) := A → A → A → A → A × A

-- The first two arguments are the pivot entries, the next two
-- are the entries in one column. Both results use the old values.
def mix (turn : Turn A) (i : Nat) (x y : Row A) (j : Nat) :=
  turn (x i) (y i) (x j) (y j)

def insert (turn : Turn A) (i : Nat) : List (Row A) → Row A → List (Row A)
  | [], _ => []
  | x :: xs, y =>
    let pair := mix turn i x y
    (fun j => (pair j).1) :: insert turn (i+1) xs (fun j => (pair j).2)

def cut (z : A) (i : Nat) (x : Row A) : Row A :=
  fun j => if i ≤ j then x j else z

def upper (z : A) (i : Nat) : List (Row A) → List (Row A)
  | [] => []
  | x :: xs => cut z i x :: upper z (i+1) xs

-- Only evaluate the live suffix of the pivot row. The incoming row
-- buffer need not be updated at or to the left of the pivot.
def update (turn : Turn A) (z : A) (i : Nat) : List (Row A) → Row A → List (Row A)
  | [], _ => []
  | x :: xs, y =>
    let pair := mix turn i x y
    cut z i (fun j => (pair j).1) ::
      update turn z (i+1) xs (fun j => if i < j then (pair j).2 else y j)

theorem update_eq (turn : Turn A) (z : A) (i : Nat) (rs : List (Row A))
    (y v : Row A) (same : ∀ j, i ≤ j → v j = y j) :
    update turn z i (upper z i rs) v = upper z i (insert turn i rs y) := by
  induction rs generalizing i y v with
  | nil => rfl
  | cons x xs ih =>
    have eq (j : Nat) (h : i ≤ j) : mix turn i (cut z i x) v j = mix turn i x y j := by
      simp [mix, cut, h, same i (Nat.le_refl i), same j h]
    simp only [upper, update, insert, List.cons.injEq]
    constructor
    · funext j
      by_cases h : i ≤ j
      · simp only [cut, ite_eq_left h]
        exact congrArg Prod.fst (eq j h)
      · simp [cut, h]
    · apply ih
      intro j h
      rw [ite_eq_left (show i < j from h), eq j (Nat.le_of_lt h)]

theorem fold_eq (turn : Turn A) (z : A) (rs input : List (Row A)) :
    input.foldl (update turn z 0) (upper z 0 rs) =
      upper z 0 (input.foldl (insert turn 0) rs) := by
  induction input generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, update_eq turn z 0 rs x x (fun _ _ => rfl), ih, List.foldl_cons]

theorem blocks_eq (turn : Turn A) (z : A) (rs : List (Row A)) (blocks : List (List (Row A))) :
    blocks.foldl (fun r block => block.foldl (update turn z 0) r) (upper z 0 rs) =
      upper z 0 (blocks.flatten.foldl (insert turn 0) rs) := by
  rw [← List.foldl_flatten, fold_eq]

-- A site names a pivot and an input row. A tiled execution can
-- interleave disjoint sites, with arbitrary rounding in each turn.
abbrev Site := Nat × Nat
abbrev Buffers (A : Type) := (Nat → Row A) × (Nat → Row A)

private def put (f : Nat → Row A) (i : Nat) (v : Row A) : Nat → Row A :=
  fun k => if k = i then v else f k

def rotate (turn : Turn A) (z : A) (b : Buffers A) (p : Site) : Buffers A :=
  let i := p.1
  let y := b.2 p.2
  let pair := mix turn i (b.1 i) y
  (put b.1 i (cut z i (fun j => (pair j).1)),
   put b.2 p.2 (fun j => if i < j then (pair j).2 else y j))

private theorem put_swap (f : Nat → Row A) (x y : Row A) {i j : Nat} (ne : i ≠ j) :
    put (put f i x) j y = put (put f j y) i x := by
  funext k
  by_cases h : k = i
  · subst k
    simp [put, ne]
  · simp [put, h]

theorem independent (turn : Turn A) (z : A) (b : Buffers A) {p q : Site}
    (hp : p.1 ≠ q.1) (hr : p.2 ≠ q.2) :
    rotate turn z (rotate turn z b p) q = rotate turn z (rotate turn z b q) p := by
  have get (f : Nat → Row A) (x : Row A) {i j : Nat} (h : i ≠ j) :
      put f i x j = f j := ite_eq_right (Ne.symm h)
  simp only [rotate, get _ _ hp, get _ _ hr, get _ _ (Ne.symm hp), get _ _ (Ne.symm hr)]
  exact Prod.ext (put_swap _ _ _ hp) (put_swap _ _ _ hr)

def visits (key : Site → Nat) (i : Nat) (xs : List Site) :=
  xs.filter (fun p => key p == i)

-- Move a site to the front. Both the outcome of the turns and the
-- subsequences for every row and pivot are invariant under the move.
private theorem bubble (turn : Turn A) (z : A) (p : Site) (xs : List Site)
    (h : ∃ tail, visits Prod.fst p.1 xs = p :: tail)
    (k : ∃ tail, visits Prod.snd p.2 xs = p :: tail) :
    ∃ ys, (∀ b, xs.foldl (rotate turn z) b =
                    ys.foldl (rotate turn z) (rotate turn z b p)) ∧
      ∀ (key : Site → Nat) (i : Nat), (key = Prod.fst ∨ key = Prod.snd) →
        visits key i xs = visits key i (p :: ys) := by
  induction xs with
  | nil => simp [visits] at h
  | cons q xs ih =>
    by_cases eq : q = p
    · subst q
      exact ⟨xs, fun _ => rfl, fun _ _ _ => rfl⟩
    have hp : q.1 ≠ p.1 := by
      intro same
      simp [visits, same, eq] at h
    have hr : q.2 ≠ p.2 := by
      intro same
      simp [visits, same, eq] at k
    obtain ⟨ys, move, agree⟩ := ih (by simpa [visits, hp] using h) (by simpa [visits, hr] using k)
    refine ⟨q :: ys, ?_, ?_⟩
    · intro b
      rw [List.foldl_cons, move, independent turn z b hp hr, List.foldl_cons]
    · intro key i choice
      have ne : key q ≠ key p := by rcases choice with rfl | rfl <;> assumption
      have same := agree key i choice
      simp only [visits, List.filter_cons] at same ⊢
      rw [same]
      by_cases eqq : key q = i
      · have neq : key p ≠ i := by
          rw [← eqq]
          exact Ne.symm ne
        simp [eqq, neq]
      · simp [eqq]

theorem schedule_eq (turn : Turn A) (z : A) (b : Buffers A) (xs ys : List Site)
    (pivots : ∀ i, visits Prod.fst i xs = visits Prod.fst i ys)
    (rows : ∀ i, visits Prod.snd i xs = visits Prod.snd i ys) :
    xs.foldl (rotate turn z) b = ys.foldl (rotate turn z) b := by
  induction xs generalizing b ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q rest => simpa [visits] using pivots q.1
  | cons p xs ih =>
    obtain ⟨rest, move, agree⟩ := bubble turn z p ys
      (by rw [← pivots]; simp [visits]) (by rw [← rows]; simp [visits])
    rw [move, List.foldl_cons]
    apply ih
    · intro i
      have h := (pivots i).trans (agree Prod.fst i (Or.inl rfl))
      by_cases same : p.1 = i <;> simpa [visits, same] using h
    · intro i
      have h := (rows i).trans (agree Prod.snd i (Or.inr rfl))
      by_cases same : p.2 = i <;> simpa [visits, same] using h

end Yulang.BlockQR
