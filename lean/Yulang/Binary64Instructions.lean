import Yulang.Binary64Plan

/-!
# Shared fixed-word instructions for evaluation and emission

`run` interprets the instructions over naturals. `Binary64Word` bounds
the arguments and all intermediate arithmetic. Subtraction saturates
at zero, including in the subnormal band. The branch that separates
the two possible spacings never depends on an approximate float.
-/
namespace Yulang.Binary64Bands.Plan

open Binary64Rounding

structure Ops (W B : Type) where
  bind : String → W → (W → W) → W
  bindB : String → B → (B → W) → W
  lit : Nat → W
  add : W → W → W
  sub : W → W → W
  mul : W → W → W
  div : W → W → W
  rem : W → W → W
  min : W → W → W
  lt : W → W → B
  le : W → W → B
  eq : W → W → B
  either : B → B → B
  both : B → B → B
  neg : B → B
  choose : B → W → W → W

def interpret : Ops Nat Bool where
  bind _ x f := f x
  bindB _ x f := f x
  lit := id
  add := Nat.add
  sub := Nat.sub
  mul := Nat.mul
  div := Nat.div
  rem := Nat.mod
  min := Nat.min
  lt x y := decide (x < y)
  le x y := decide (x ≤ y)
  eq x y := decide (x = y)
  either := or
  both := and
  neg := not
  choose b x y := if b then x else y

namespace Ops

variable {W B : Type} (op : Ops W B)

def band (p d : W) : W :=
  op.choose (op.le d p)
    (op.add (op.min (op.sub p d) (op.lit 1025)) (op.lit 1021))
    (op.sub (op.lit 1021) (op.sub d p))

def test (pb db s : W) : Test → B
  | .empty => op.eq pb (op.lit 0)
  | .huge => op.le (op.lit 2046) s
  | .one => op.eq db (op.lit 1)
  | .short => op.both (op.le pb (op.lit 64)) (op.le db (op.lit 64))
  | .left => op.le s (op.lit 1075)

def step (q : W) := op.lt q (op.lit (4*hidden))

def rank (s whole : W) := op.add (op.mul s (op.lit hidden)) whole

def keep (r rem whole : W) (sticky : B) :=
  op.either (op.lt rem r) (op.both (op.both (op.eq rem r) (op.neg sticky))
    (op.eq (op.rem whole (op.lit 2)) (op.lit 0)))

def limit (x : W) (keep : B) :=
  op.bind "rounded" (op.choose keep x (op.add x (op.lit 1))) fun rounded =>
  op.min rounded (op.lit finiteLimit)

def lane (s q r : W) (sticky : B) :=
  op.bind "divisor" (op.mul (op.lit 2) r) fun divisor =>
  op.bind "whole" (op.div q divisor) fun whole =>
  op.bind "rem" (op.rem q divisor) fun rem =>
  op.bind "rank" (op.rank s whole) fun x =>
  op.bindB "keep" (op.keep r rem whole sticky) fun k =>
  op.limit x k

def run (s q : W) (sticky : B) :=
  op.bindB "low" (op.step q) fun low =>
  op.bind "exponent" (op.choose low s (op.add s (op.lit 1))) fun exponent =>
  op.bind "half" (op.choose low (op.lit 1) (op.lit 2)) fun r =>
  op.lane exponent q r sticky

def signed (neg : B) (x : W) :=
  op.bind "sign" (op.choose neg (op.lit (2^63)) (op.lit 0)) fun sign =>
  op.add sign x

end Ops

theorem test_eq (a : Lengths) (t : Test) :
    interpret.test a.pb a.db a.s t = t.holds a := by
  apply Bool.eq_iff_iff.mpr
  cases t <;> simp [Ops.test,interpret,Test.holds]

theorem band_eq (p d : Nat) : interpret.band p d = clipped p d := by
  simp [Ops.band,interpret,clipped]

theorem lane_eq (s r : Nat) (c : Chunk) :
    interpret.lane s c.leading r c.sticky = finish s r c := by
  simp only [Ops.lane,Ops.keep,Ops.rank,Ops.limit,interpret,id_eq,finish,Chunk.keep,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,and_assoc]
  exact Nat.min_comm _ _

theorem run_eq_pick (s : Nat) (c : Chunk) :
    interpret.run s c.leading c.sticky = pick s c := by
  simp only [Ops.run,Ops.step,interpret,id_eq,decide_eq_true_eq,pick]
  split <;> exact lane_eq _ _ _

theorem signed_eq (negative : Bool) (p d : Nat) :
    interpret.signed negative (run p d) = word negative p d := rfl

end Yulang.Binary64Bands.Plan
