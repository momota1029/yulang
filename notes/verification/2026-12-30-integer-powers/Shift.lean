import Std

namespace Shift

abbrev Sequence := Nat → Int
abbrev Poly := List (Nat × Int)

def eval (s : Sequence) (i : Nat) : Poly → Int
  | [] => 0
  | (k,c)::p => c*s (i+k) + eval s i p

def Represents (s : Sequence) (n : Nat) (p : Poly) : Prop :=
  ∀ i, eval s i p = s (i+n)

def times (k : Nat) (c : Int) (p : Poly) : Poly :=
  p.map fun (j,d) => (k+j,c*d)

def product (p q : Poly) : Poly :=
  p.flatMap fun (k,c) => times k c q

theorem plus (p q : Poly) (s : Sequence) (i : Nat) :
    eval s i (p++q) = eval s i p + eval s i q := by
  induction p with
  | nil => simp [eval]
  | cons x t h =>
    obtain ⟨k,c⟩ := x
    simp [eval, h, Int.add_assoc]

theorem scaled (s : Sequence) (i k : Nat) (c : Int) (p : Poly) :
    eval s i (times k c p) = c * eval s (i+k) p := by
  induction p with
  | nil => simp [times, eval]
  | cons x t h =>
    obtain ⟨j,d⟩ := x
    simp only [times, List.map_cons, eval, Int.mul_add, Int.mul_assoc, Nat.add_assoc] at *
    rw [h]

theorem displaced (s : Sequence) (i n : Nat) (p : Poly) :
    eval (fun j => s (j+n)) i p = eval s (i+n) p := by
  induction p with
  | nil => rfl
  | cons x t h =>
    obtain ⟨j,d⟩ := x
    simp only [eval, h]
    rw [show i+j+n = i+n+j by omega]

theorem composed (s : Sequence) (i : Nat) (p q : Poly) :
    eval s i (product p q) = eval (fun j => eval s j q) i p := by
  induction p with
  | nil => rfl
  | cons x t h =>
    obtain ⟨j,d⟩ := x
    simp only [product, List.flatMap_cons] at *
    rw [plus, scaled, h, eval]

theorem initial (s : Sequence) : Represents s 0 [(0,1)] := by
  intro i
  simp [eval]

theorem digit (s : Sequence) (n bit : Nat) (p : Poly)
    (h : Represents s n p) : Represents s (2*n+bit) (times bit 1 (product p p)) := by
  intro i
  rw [scaled, Int.one_mul, composed]
  have e : (fun j => eval s j p) = fun j => s (j+n) := funext h
  rw [e, displaced, h]
  congr 1
  omega

-- q is 1 for addition and -1 for subtraction. Replacement works for
-- all integer coefficients, including a negative or zero high term.
theorem reduce (s : Sequence) (a b : Nat) (q : Int)
    (law : ∀ i, max a b ≤ i → s i = s (i-a) + q*s (i-b))
    (k : Nat) (hk : max a b ≤ k) (c : Int) (p : Poly) (i : Nat) :
    eval s i ((k,c)::p) = eval s i ((k-a,c)::(k-b,c*q)::p) := by
  simp only [eval]
  rw [law (i+k) (by omega), show i+k-a = i+(k-a) by omega,
    show i+k-b = i+(k-b) by omega, Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem collect (s : Sequence) (i k : Nat) (u v : Int) (p : Poly) :
    eval s i ((k,u)::(k,v)::p) = eval s i ((k,u+v)::p) := by
  simp [eval, Int.add_mul, Int.add_assoc]

theorem read (s : Sequence) (n : Nat) (p : Poly) (h : Represents s n p) :
    eval s 0 p = s n := by simpa using h 0

#print axioms initial
#print axioms digit
#print axioms reduce
#print axioms collect
#print axioms read
end Shift
