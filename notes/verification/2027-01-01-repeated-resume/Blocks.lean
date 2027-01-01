import Std

/-! Ordered sums of positive powers. No zero, unit, additive inverse,
    commutation, or distribution on the other side is assumed. -/
namespace OrderedPowers

structure Laws (A : Type) where
  plus : A → A → A
  mul : A → A → A
  append : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  dist : ∀ a b c, mul a (plus b c) = plus (mul a b) (mul a c)

variable {A : Type} (r : Laws A)

/-- Use the opposite product when (x+y)z = xz+yz is the available law. -/
def opposite (add mul : A → A → A)
    (ha : ∀ a b c, add (add a b) c = add a (add b c))
    (hm : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hd : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)) : Laws A :=
  ⟨add, fun a b => mul b a, ha, fun a b c => (hm c b a).symm, fun a b c => hd b c a⟩

structure Block (A : Type) where
  power : A
  total : A

def act (b : Block A) (x : A) := r.plus b.total (r.mul b.power x)

def join (b c : Block A) : Block A :=
  ⟨r.mul b.power c.power, r.plus b.total (r.mul b.power c.total)⟩

theorem compose (b c : Block A) (x : A) :
    act r (join r b c) x = act r b (act r c x) := by
  simp only [act, join, r.append, r.dist, r.assoc]

theorem associative (b c d : Block A) :
    join r (join r b c) d = join r b (join r c d) := by
  simp only [join, r.append, r.dist, r.assoc]

/-- Index k encodes k+1 steps. A single step is already a nonempty block. -/
def slow (b : Block A) : Nat → Block A
  | 0 => b
  | k+1 => join r (slow b k) b

theorem concat (b : Block A) (m n : Nat) :
    join r (slow r b m) (slow r b n) = slow r b (m+n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change join r (slow r b m) (join r (slow r b n) b) = join r (slow r b (m+n+1)) b
    rw [← associative, ih]

/-- Read bits after the leading one, most significant first. -/
def bits (b : Block A) (cur : Block A) : List Bool → Block A
  | [] => cur
  | x::xs =>
    let twice := join r cur cur
    bits b (if x then join r twice b else twice) xs

def value (n : Nat) : List Bool → Nat
  | [] => n
  | x::xs => value (n+n + if x then 1 else 0) xs

theorem scan (b : Block A) (xs : List Bool) (k : Nat) :
    bits r b (slow r b k) xs = slow r b (value (k+1) xs - 1) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp only [bits, value, Bool.false_eq_true, ↓reduceIte, concat, Nat.add_zero]
      rw [ih, show k+k+1+1 = k+1+(k+1) by omega]
    · simp only [bits, value, ↓reduceIte, concat]
      rw [← slow, ih, show k+k+1+1+1 = k+1+(k+1)+1 by omega]

/-- For b=(a,a) the second field is a + a² + ... + a^(k+1), in order. -/
def sequential (a : A) : Nat → Block A
  | 0 => ⟨a,a⟩
  | k+1 =>
    let prev := sequential a k
    let next := r.mul prev.power a
    ⟨next, r.plus prev.total next⟩

theorem ordered (a : A) (xs : List Bool) :
    bits r ⟨a,a⟩ ⟨a,a⟩ xs = sequential r a (value 1 xs - 1) := by
  have h : ∀ k, slow r ⟨a,a⟩ k = sequential r a k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [slow, ih, sequential]; rfl
  exact (scan r ⟨a,a⟩ xs 0).trans (h _)

#print axioms compose
#print axioms associative
#print axioms concat
#print axioms scan
#print axioms ordered
end OrderedPowers

namespace FunctionExample
open OrderedPowers

/-- Multiply in execution order. The additive group is pointwise integer addition. -/
def actions : Laws (Int → Int) where
  plus f g x := f x + g x
  mul f g x := g (f x)
  append f g h := funext fun x => Int.add_assoc (f x) (g x) (h x)
  assoc _ _ _ := rfl
  dist _ _ _ := rfl

def square (x : Int) := x*x
def scale (n x : Int) := n*x

theorem otherSideFails :
    actions.mul (actions.plus id id) square 1 ≠
    actions.plus (actions.mul id square) (actions.mul id square) 1 := by decide

/-- Multiplying the varying item on the wrong side by a fixed element
    gives 0, 1, 4. The integer endpoint identity for the sum fails. -/
theorem noEndpoints :
    let y := fun i => actions.mul (scale i) square 1
    2 * (y 0 + y 1 + y 2) ≠ 3 * (y 0 + y 2) := by decide

#print axioms otherSideFails
#print axioms noEndpoints
end FunctionExample
