import Fresh.EffectNestedMerge

/-! Records are observed through lookup. Overlay does not force any
    payload equality between a visible field and a hidden one. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args

abbrev Row (A : Type) := Nat → Option A

variable {A : Type}

def empty : Row A := fun _ => none
def single (x : Nat) (a : A) : Row A := fun y => if x = y then some a else none
def overlay (l r : Row A) : Row A := fun x => (l x).or (r x)

def fields : List (Nat × A) → Row A
  | [] => empty
  | (x,a) :: xs => overlay (single x a) (fields xs)

theorem append (xs ys : List (Nat × A)) :
    fields (xs ++ ys) = overlay (fields xs) (fields ys) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append,fields,fields,ih]
    funext x
    simp only [overlay]
    cases single p.1 p.2 x <;> rfl

theorem shadow (x : Nat) (a b : A) (tail : Row A) :
    overlay (single x a) (overlay (single x b) tail) = overlay (single x a) tail := by
  funext y
  by_cases h : x = y <;> simp [overlay,single,h]

inductive Field (A : Type) where
  | absent
  | required (value : A)
  | optional (value : A)

def Field.Has (v : Option A) : Field A → Prop
  | .absent => v = none
  | .required a => v = some a
  | .optional a => v = none ∨ v = some a

def Field.options : Field A → List (Option A)
  | .absent => [none]
  | .required a => [some a]
  | .optional a => [none,some a]

theorem Field.exact (d : Field A) (x) : x ∈ d.options ↔ d.Has x := by
  cases d <;> simp [options,Has]

def Field.witness : Field A → Option A
  | .required a => some a
  | _ => none

theorem Field.realized (d : Field A) : d.Has d.witness := by
  cases d <;> simp [Has,witness]

/-- A choice is between whole records. Each operand of a merge
    supplies one record. The result keeps the first visible field. -/
inductive Shape (A : Type) where
  | row (spec : Nat → Field A)
  | alt (l r : Shape A)
  | merge (l r : Shape A)

namespace Shape

def Has : Shape A → Row A → Prop
  | .row f, v => ∀ i, (f i).Has (v i)
  | .alt l r, v => l.Has v ∨ r.Has v
  | .merge l r, v => ∃ a b, l.Has a ∧ r.Has b ∧ v = overlay a b

theorem inhabited (d : Shape A) : ∃ r, d.Has r := by
  induction d with
  | row f => exact ⟨fun i => (f i).witness,fun i => (f i).realized⟩
  | alt _ _ a _ =>
    obtain ⟨r,h⟩ := a
    exact ⟨r,.inl h⟩
  | merge _ _ a b =>
    obtain ⟨r,h⟩ := a
    obtain ⟨s,k⟩ := b
    exact ⟨_,r,s,h,k,rfl⟩

def fixed (v : Row A) : Shape A := .row fun i =>
  match v i with
  | some a => .required a
  | none => .absent

theorem fixed_exact (v w : Row A) : (fixed v).Has w ↔ w = v := by
  have h (i) : (match v i with
      | some a => Field.required a
      | none => Field.absent).Has (w i) ↔ w i = v i := by
    cases v i <;> rfl
  exact ⟨fun ok => funext fun i => (h i).mp (ok i),fun e i => (h i).mpr (congrFun e i)⟩

def unknown (slots : Nat → A) : Shape A := .row fun x => .optional (slots x)

def choices (x : Nat) : Shape A → List (Option A)
  | .row f => (f x).options
  | .alt l r => l.choices x ++ r.choices x
  | .merge l r => (l.choices x).flatMap fun
    | some a => [some a]
    | none => r.choices x

end Shape
end Fresh.Effect.Branch.Regular.Nested.Args
