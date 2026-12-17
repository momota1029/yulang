import Fresh.UnionSafe

/-! Canonical word representation and checked primitive operations.
This part is independent of program selection and the tape optimizer. -/
namespace Fresh.WordMachine
open Interval.UnionFlow

inductive Word where
  | small (i : Int64)
  | bit (b : Bool)
  | boxed (v : Value)
  deriving Repr

def unpack : Word → Value
  | .small i => .num i.toInt
  | .bit b => .bit b
  | .boxed v => v

def fits (n : Int) := decide (-2^63 ≤ n ∧ n < 2^63)

def pack : Value → Word
  | .num i => if fits i then .small (Int64.ofInt i) else .boxed (.num i)
  | .bit b => .bit b
  | v => .boxed v

theorem roundtrip (v) : unpack (pack v) = v := by
  cases v with
  | num i =>
    simp only [pack,fits,decide_eq_true_eq]
    split
    next h => exact congrArg Value.num (Int64.toInt_ofInt_of_le h.1 h.2)
    rfl
  | _ => rfl

/-- The flag is the signed overflow test of checked arithmetic. An
    out-of-range result goes through the ordinary arbitrary precision op. -/
def checked (n : Int) (low : Int64) : Option Word :=
  if fits n then some (.small low) else none

def fast : Op → Word → Word → Option Word
  | .add,.small i,.small j => checked (i.toInt + j.toInt) (i+j)
  | .sub,.small i,.small j => checked (i.toInt - j.toInt) (i-j)
  | .mul,.small i,.small j => checked (i.toInt * j.toInt) (i*j)
  | .eq,.small i,.small j => some (.bit (decide (i = j)))
  | .less,.small i,.small j => some (.bit (decide (i < j)))
  | .greater,.small i,.small j => some (.bit (decide (j < i)))
  | _,_,_ => none

theorem checked_exact {n low v} (bits : low.toInt = n.bmod (2^64))
    (ok : checked n low = some v) : unpack v = .num n := by
  simp only [checked,fits,decide_eq_true_eq] at ok
  split at ok
  next h =>
    cases ok
    have back := Int64.toInt_ofInt_of_le h.1 h.2
    rw [Int64.toInt_ofInt] at back
    exact congrArg Value.num (bits.trans back)
  contradiction

theorem fast_exact {op x y v} (ok : fast op x y = some v) :
    binary op (unpack x) (unpack y) = .ok (unpack v) := by
  cases x <;> cases y <;> cases op <;> simp only [fast] at ok <;> try contradiction
  · rw [checked_exact (Int64.toInt_add ..) ok]; rfl
  · rw [checked_exact (Int64.toInt_sub ..) ok]; rfl
  · rw [checked_exact (Int64.toInt_mul ..) ok]; rfl
  all_goals cases ok; simp only [unpack,binary,Int64.toInt_inj,Int64.lt_iff_toInt_lt]

def apply (op : Op) (x y : Word) (k : Word → Outcome) : Outcome :=
  match fast op x y with
  | some v => k v
  | none => (binary op (unpack x) (unpack y)).bind fun v => k (pack v)

theorem applied (op x y) (k : Word → Outcome) (f : Value → Outcome)
    (ih : ∀ v, k v = f (unpack v)) :
    apply op x y k = (binary op (unpack x) (unpack y)).bind f := by
  unfold apply
  split
  next v hit => rw [fast_exact hit]; exact ih v
  simp only [ih,roundtrip]

end Fresh.WordMachine
