import Yulang.RegisterCalls

/-! At a fixed width each operand can visit its source independently
    in either direction. The operation need not commute. -/
namespace FacingColumns
variable {α β γ : Type}

def oriented (backwards : Bool) (xs : List α) :=
  if backwards then xs.reverse else xs

def read (backwards : Bool) (xs : List α) (i : Nat) : Option α :=
  if i < xs.length then
    xs[if backwards then xs.length - 1 - i else i]?
  else none

theorem same (b : Bool) (xs : List α) (i : Nat) :
    read b xs i = (oriented b xs)[i]? := by
  by_cases h : i < xs.length
  · cases b
    · simp [read, oriented, h]
    · have k : xs.length - 1 - i < xs.length := by omega
      simp [read, oriented, h, k, List.getElem_reverse]
  · cases b <;> simp [read, oriented, h]

theorem pair (xs : List α) (ys : List β) (a b : Bool) (op : α → β → γ) (i : Nat) :
    (op <$> read a xs i <*> read b ys i) =
    (List.zipWith op (oriented a xs) (oriented b ys))[i]? := by
  rw [same, same]
  generalize oriented a xs = l
  generalize oriented b ys = r
  induction l generalizing r i with
  | nil => simp; rfl
  | cons x l ih =>
    cases r with
    | nil =>
      simp
      cases (x :: l)[i]? <;> rfl
    | cons y r =>
      cases i with
      | zero => rfl
      | succ i => exact ih i r

#print axioms same
#print axioms pair
end FacingColumns
