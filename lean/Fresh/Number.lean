import Fresh.Primitive
import Yulang.Binary64SourceDecimal

/-! Exact rationals and one-round conversion to binary64.
    The token elaborator rejects static overflow. Value conversion
    instead returns a signed infinity on overflow. -/
namespace Fresh.Number
open Yulang.Binary64 (Value)
open Yulang.Binary64Overflow

def fraction (num : Int) (den : Nat) (pos : 0 < den) : Rat :=
  let g := Nat.gcd num.natAbs den
  let q := num.natAbs / g
  let signed := if num < 0 then -(Int.ofNat q) else Int.ofNat q
  have gp := Nat.gcd_pos_of_pos_right num.natAbs pos
  have mag : signed.natAbs = q := by
    dsimp only [signed]
    split <;> simp
  ⟨signed,den / g,Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_right _ pos) gp),by
    rw [mag]; exact Nat.coprime_div_gcd_div_gcd gp⟩

def divide (i j : Int) : Option Rat :=
  if h : j.natAbs = 0 then none else
    some (fraction (if j < 0 then -i else i) j.natAbs (Nat.pos_of_ne_zero h))

theorem divide_zero (i j) : divide i j = none ↔ j = 0 := by
  simp [divide]

def binary64 (neg : Bool) (n d : Nat) (pos : 0 < d) : Value :=
  if fit : FiniteRounding n d then round neg n d pos fit
  else Yulang.Binary64.infinity neg

theorem nearest (neg n d pos) (fit : FiniteRounding n d) :
    Rounds neg n d (binary64 neg n d pos) := by
  rw [binary64,dite_eq_left fit]
  exact round_correct ..

theorem overflow (neg n d pos) (big : ¬ FiniteRounding n d) :
    binary64 neg n d pos = Yulang.Binary64.infinity neg := by
  rw [binary64,dite_eq_right big]

def toFloat (q : Rat) :=
  binary64 (decide (q.num < 0)) (q.num.natAbs * 2^1074) q.den (Nat.pos_of_ne_zero q.den_nz)

theorem convert_int (i : Int) : toFloat (Rat.ofInt i) =
    binary64 (decide (i < 0)) (i.natAbs * 2^1074) 1 (by decide) := rfl

open Yulang.LiteralValues (DecimalToken)
open Yulang.Binary64SourceDecimal (convert)
def decimal (token : DecimalToken) := (convert token).toOption

theorem decimal_exact (token) : (decimal token).isSome ↔
    ∃ v, Yulang.Binary64SourceDecimal.Rounds token v := by
  rw [← Yulang.Binary64SourceDecimal.convert_success_exact]
  unfold decimal
  cases convert token <;> simp [Except.toOption]

inductive Arithmetic where
  | add | sub | mul | div | eq | less | greater
  deriving Repr, DecidableEq

def ratOp (op : Arithmetic) (a b : Rat) : Option Rat :=
  let x := a.num * b.den
  let y := b.num * a.den
  let d := a.den * b.den
  have h : 0 < d := Nat.mul_pos (Nat.pos_of_ne_zero a.den_nz) (Nat.pos_of_ne_zero b.den_nz)
  match op with
  | .add => some (fraction (x+y) d h)
  | .sub => some (fraction (x-y) d h)
  | .mul => some (fraction (a.num*b.num) d h)
  | .div => divide x y
  | .eq | .less | .greater => none

open Yulang.Binary64 (number infinity zero units)
def nan := Yulang.Binary64.nan false ⟨2^51,by decide⟩ (by decide)
def negate (x : Value) : Value := {x with negative := !x.negative}

/-- Finite binary64 values share a unit of 2^(-1074). The signs of
    infinities order them outside all finite values. NaNs are unordered. -/
def less (a b : Value) : Bool :=
  match number a, number b with
  | none,_ | _,none => false
  | some (.finite x),some (.finite y) => decide (x < y)
  | some (.infinite x),some (.infinite y) => x && !y
  | some (.infinite x),_ => x
  | _,some (.infinite y) => !y

def add (a b : Value) : Value :=
  match number a, number b with
  | none,_ | _,none => nan
  | some (.infinite x),some (.infinite y) => if x == y then a else nan
  | some (.infinite _),_ => a
  | _,some (.infinite _) => b
  | some (.finite x),some (.finite y) =>
    let z := x + y
    let neg := if z = 0 then a.negative && b.negative else decide (z < 0)
    binary64 neg z.natAbs 1 (by decide)

def mul (a b : Value) : Value :=
  let neg := a.negative != b.negative
  match number a,number b with
  | none,_ | _,none => nan
  | some (.finite x),some (.finite y) =>
    binary64 neg (x.natAbs * y.natAbs) (2^1074) (Nat.pow_pos (by decide))
  | some (.finite x),_ | _,some (.finite x) => if x = 0 then nan else infinity neg
  | _,_ => infinity neg

def div (a b : Value) : Value :=
  let neg := a.negative != b.negative
  match number a,number b with
  | none,_ | _,none | some (.infinite _),some (.infinite _) => nan
  | _,some (.infinite _) => zero neg
  | some (.infinite _),_ => infinity neg
  | some (.finite x),some (.finite y) =>
    if h : y.natAbs = 0 then (if x = 0 then nan else infinity neg)
    else binary64 neg (x.natAbs * 2^1074) y.natAbs (Nat.pos_of_ne_zero h)

/-- Exact decimal notation for the reference interpreter. -/
def showFloat (v : Value) : String :=
  let sign := if v.negative then "-" else ""
  match number v with
  | none => "NaN"
  | some (.infinite _) => sign ++ "inf"
  | some (.finite x) =>
    let n := Nat.toDigits 10 (x.natAbs * 5^1074)
    let digits := List.replicate (1075-n.length) '0' ++ n
    let i := digits.length - 1074
    let decimals := (digits.drop i).reverse.dropWhile (fun c => decide (c = '0'))
    sign ++ String.ofList (digits.take i) ++ "." ++
      (if decimals.isEmpty then "0" else String.ofList decimals.reverse)

end Fresh.Number
