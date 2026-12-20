import Std

/-! Streaming least squares with two predictors. The QR identities below
    concern exact operations and normalized rotations. They do not model
    floating point rounding or the convergence of a numerical solver. -/
namespace Yulang.StreamingFit

section QR
variable {R : Type} [Lean.Grind.CommRing R]

structure Row (R : Type) where
  a : R
  b : R
  c : R
  y : R

def mix (u v : R) (p q : Row R) : Row R :=
  ⟨u*p.a + v*q.a, u*p.b + v*q.b, u*p.c + v*q.c, u*p.y + v*q.y⟩

def loss (p : Row R) (x y z : R) :=
  let r := p.a*x + p.b*y + p.c*z - p.y
  r*r

structure Rotation (R : Type) [Lean.Grind.CommRing R] where
  c : R
  s : R
  unit : c*c + s*s = 1

theorem pair_eq (g : Rotation R) (p q : Row R) (x y z : R) :
    loss (mix g.c g.s p q) x y z + loss (mix (-g.s) g.c p q) x y z =
      loss p x y z + loss q x y z := by
  calc
    _ = (g.c*g.c + g.s*g.s) * (loss p x y z + loss q x y z) := by
      unfold loss mix
      grind
    _ = _ := by rw [g.unit]; grind

-- Rotate each pivot against the incoming row. When its three entries
-- have vanished, only the squared residual contributes to the objective.
theorem insert_eq (g h k : Rotation R) (p q r row : Row R) (x y z : R)
    (zero : let t := mix (-k.s) k.c r (mix (-h.s) h.c q (mix (-g.s) g.c p row))
            t.a = 0 ∧ t.b = 0 ∧ t.c = 0) :
    let u := mix (-g.s) g.c p row
    let v := mix (-h.s) h.c q u
    let w := mix (-k.s) k.c r v
    loss (mix g.c g.s p row) x y z + loss (mix h.c h.s q u) x y z +
      loss (mix k.c k.s r v) x y z + w.y*w.y =
      loss p x y z + loss q x y z + loss r x y z + loss row x y z := by
  intro u v w
  have p1 : loss (mix g.c g.s p row) x y z + loss u x y z =
      loss p x y z + loss row x y z := pair_eq g p row x y z
  have p2 : loss (mix h.c h.s q u) x y z + loss v x y z =
      loss q x y z + loss u x y z := pair_eq h q u x y z
  have p3 : loss (mix k.c k.s r v) x y z + loss w x y z =
      loss r x y z + loss v x y z := pair_eq k r v x y z
  have last : loss w x y z = w.y*w.y := by
    change w.a = 0 ∧ w.b = 0 ∧ w.c = 0 at zero
    unfold loss
    rw [zero.1, zero.2.1, zero.2.2]
    grind
  rw [last] at p3
  grind

-- A weighted row with w² = p(1-p) and w*b = label-p contributes
-- exactly the linearized logistic score for a displacement d.
theorem weighted_eq (w b p label d : R) (weight : w*w = p*(1-p))
    (response : w*b = label-p) :
    w*(b - w*d) = label - p - p*(1-p)*d := by
  calc
    _ = w*b - w*w*d := by grind
    _ = _ := by rw [weight, response]

-- At zero log odds the square root of the weight is half. Doubling
-- both sides gives the original design and responses -2 or 2.
theorem first_eq (t label d : R) (half : t+t = 1) :
    let b := 2*label - 1
    t*t = t*(1-t) ∧ t*b = label-t ∧
      (2*b-d)*(2*b-d) = 4*(b-t*d)*(b-t*d) := by
  intro b
  have h : t*2 = 1 := by grind
  have scale : 2*b-d = 2*(b-t*d) := by grind
  rw [scale]
  unfold b
  grind

end QR

section Shared
variable {A S G T B : Type}

-- The design state determines the rotations without consulting either
-- response. Rotate each response in its original order, once per row.
def single (insert : S → A → S × G) (applyRot : G → T → B → T)
    (value : A → B) (acc : S × T) (row : A) : S × T :=
  let (s, g) := insert acc.1 row
  (s, applyRot g acc.2 (value row))

def shared (insert : S → A → S × G) (applyRot : G → T → B → T)
    (y label : A → B) (acc : S × T × T) (row : A) : S × T × T :=
  let (s, g) := insert acc.1 row
  (s, applyRot g acc.2.1 (y row), applyRot g acc.2.2 (label row))

theorem shared_eq (insert : S → A → S × G) (applyRot : G → T → B → T)
    (y label : A → B) (s : S) (u v : T) (rows : List A) :
    let (r, p, q) := rows.foldl (shared insert applyRot y label) (s, u, v)
    (r, p) = rows.foldl (single insert applyRot y) (s, u) ∧
    (r, q) = rows.foldl (single insert applyRot label) (s, v) := by
  induction rows generalizing s u v with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rows ih =>
    exact ih (insert s row).1 (applyRot (insert s row).2 u (y row))
      (applyRot (insert s row).2 v (label row))

end Shared

section Stream
variable {A S : Type}

def pass (train : A → Bool) (f : S → A → S) (seed : S) (blocks : List (List A)) :=
  blocks.foldl (fun s rows => rows.foldl (fun acc r => if train r then f acc r else acc) s) seed

theorem pass_eq (train : A → Bool) (f : S → A → S) (seed : S) (blocks : List (List A)) :
    pass train f seed blocks = (blocks.flatten.filter train).foldl f seed := by
  rw [List.foldl_filter, List.foldl_flatten]
  rfl

theorem holdout_eq (train : A → Bool) (f : S → A → S) (seed : S) (a b : List (List A))
    (same : a.flatten.filter train = b.flatten.filter train) :
    pass train f seed a = pass train f seed b := by
  rw [pass_eq, pass_eq, same]

end Stream
end Yulang.StreamingFit
