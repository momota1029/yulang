import Std

/-! Two independently observable outputs of a row operation. The loop
    identity allows arbitrary scalar operations, including rounded ones.
    Only the least-squares identity below assumes exact arithmetic. -/
namespace Yulang.RowRotation

section Loop
variable {A B : Type}

def emit (f : A → B × B) (acc : List B × List B) (x : A) :=
  (acc.1 ++ [(f x).1], acc.2 ++ [(f x).2])

theorem emit_eq (f : A → B × B) (xs : List A) (u v : List B) :
    xs.foldl (emit f) (u, v) =
      (u ++ xs.map (fun x => (f x).1), v ++ xs.map (fun x => (f x).2)) := by
  induction xs generalizing u v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    change xs.foldl (emit f) (u ++ [(f x).1], v ++ [(f x).2]) = _
    rw [ih]
    simp

end Loop

section Exact
variable {R : Type} [Lean.Grind.CommRing R]

-- Each entry carries two row components and the corresponding
-- coefficient. Include an augmented response column with coefficient -1.
abbrev Entry (R : Type) := R × R × R

def dot (f : R → R → R) : List (Entry R) → R
  | [] => 0
  | (x, y, k) :: xs => f x y * k + dot f xs

theorem mix_eq (a b : R) (xs : List (Entry R)) :
    dot (fun x y => a*x+b*y) xs =
    a * dot (fun x _ => x) xs + b * dot (fun _ y => y) xs := by
  induction xs with
  | nil => simp only [dot]; grind
  | cons e xs ih =>
    obtain ⟨x,y,k⟩ := e
    simp only [dot, ih]
    grind

theorem residual_eq (c s : R) (unit : c*c+s*s = 1) (xs : List (Entry R)) :
    let a := dot (fun x _ => x) xs
    let b := dot (fun _ y => y) xs
    let p := dot (fun x y => c*x+s*y) xs
    let q := dot (fun x y => c*y-s*x) xs
    p*p+q*q = a*a+b*b := by
  have swap : (fun x y : R => c*y-s*x) = (fun x y => (-s)*x+c*y) := by
    funext x y
    grind
  dsimp only
  rw [swap, mix_eq, mix_eq]
  grind

end Exact
end Yulang.RowRotation
