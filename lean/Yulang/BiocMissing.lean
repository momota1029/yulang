import Yulang.BiocSummaries

/-! An explicit mask distinguishes an omitted measurement from the numeric
value zero. The reader is abstract. The list of requested coordinates may
be empty, reordered, or repeated. -/
namespace Yulang.BiocMissing

variable {A B I : Type}

def observed (skip : I → Bool) (read : I → A) : List I → List A
  | [] => []
  | i :: is => if skip i then observed skip read is else read i :: observed skip read is

def fill (skip : I → Bool) (replacement read : I → A) (i : I) :=
  if skip i then replacement i else read i

theorem visible (skip : I → Bool) (read : I → A) (is : List I) :
    observed skip read is = (is.filter (fun i => !(skip i))).map read := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : skip i <;> simp [observed, h, ih]

theorem length_split (skip : I → Bool) (read : I → A) (is : List I) :
    (observed skip read is).length + is.countP skip = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : skip i <;> simp [observed, h] <;> omega

theorem complete (skip : I → Bool) (read : I → A) (is : List I) :
    is.any skip = false ↔ (observed skip read is).length = is.length := by
  have lengths := length_split skip read is
  have hit := BiocSummaries.any_hit skip is
  constructor
  · intro h
    have hn : ¬0 < is.countP skip := by
      intro pos
      have ht := hit.mpr pos
      simp [h] at ht
    omega
  · intro h
    cases ht : is.any skip with
    | false => rfl
    | true =>
      have pos := hit.mp ht
      omega

-- Agreeing on the selected, unmasked part suffices for all pure reducers.
theorem ignored (skip : I → Bool) (f g : I → A) (is : List I)
    (agree : ∀ i ∈ is, skip i = false → f i = g i) :
    observed skip f is = observed skip g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun j mem => agree j (List.mem_cons_of_mem i mem))
    cases h : skip i with
    | true => simp [observed, h, rest]
    | false => simp [observed, h, rest, agree i (by simp) h]

theorem observed_fill (skip : I → Bool) (replacement read : I → A) (is : List I) :
    observed skip (fill skip replacement read) is = observed skip read is := by
  apply ignored
  intro i _ h
  simp [fill, h]

theorem fill_at (skip : I → Bool) (replacement read : I → A) (i : I) (h : skip i = true) :
    fill skip replacement read i = replacement i := by simp [fill, h]

theorem fold_observed (step : B → A → B) (skip : I → Bool) (read : I → A)
    (is : List I) (s : B) :
    (observed skip read is).foldl step s =
      is.foldl (fun b i => if skip i then b else step b (read i)) s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => cases h : skip i <;> simp [observed, h, ih]

theorem selected {J : Type} (index : J → I) (skip : I → Bool) (read : I → A) (js : List J) :
    observed (skip ∘ index) (read ∘ index) js = observed skip read (js.map index) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [observed, ih]

abbrev Cell := Nat × Nat

def marked (cells : List Cell) (i : Cell) : Bool := decide (i ∈ cells)

theorem transposed (cells : List Cell) (i j : Nat) :
    marked (cells.map Prod.swap) (j,i) = marked cells (i,j) := by
  have h : ((j,i) ∈ cells.map Prod.swap) ↔ (i,j) ∈ cells := by
    constructor
    · intro mem
      obtain ⟨⟨x,y⟩, old, eq⟩ := List.mem_map.mp mem
      cases eq
      exact old
    · exact fun mem => List.mem_map.mpr ⟨(i,j), mem, rfl⟩
  simp [marked, h]

theorem duplicate (cells : List Cell) (i j : Cell) :
    marked (i :: i :: cells) j = marked (i :: cells) j := by
  by_cases h : j = i <;> simp [marked, h]

theorem union (a b : List Cell) (i : Cell) :
    marked (a ++ b) i = (marked a i || marked b i) := by simp [marked]

end Yulang.BiocMissing
