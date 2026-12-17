import Std

/-! Scalar bounds in rows.rs use recursive::branch::infer::Union::lub.
The u8 representation follows interval::Base. Int, Rat and Float use
bits 0, 3 and 4. Canonicalization drops the strictly smaller numeric
tags, leaving all other bits unchanged. Unit and range are independent.
Inputs may be noncanonical. The final joins are compared as stored
bounds, including their canonical representation. -/
namespace Yulang.UnifiedInference.SccProjection.Region

structure Lower where
  scalars : BitVec 8
  unit : Bool
  range : Bool
  deriving DecidableEq, Repr

namespace Lower

private abbrev Mask := BitVec 8

private def implied (x : Mask) :=
  if x.getLsbD 4 then 9#8 else if x.getLsbD 3 then 1#8 else 0#8

def canonical (x : BitVec 8) := x &&& ~~~(implied x)
def downward (x : BitVec 8) := x ||| implied x

/-- These two unary laws each cover all 256 masks by kernel reduction. -/
private theorem down_canonical : ∀ x, downward (canonical x) = downward x := by decide +kernel
private theorem canonical_down : ∀ x, canonical (downward x) = canonical x := by decide +kernel

private theorem down_or (x y : Mask) :
    downward (x ||| y) = downward x ||| downward y := by
  have eq : implied (x ||| y) = implied x ||| implied y := by
    unfold implied
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or]
    cases x.getLsbD 4 <;> cases y.getLsbD 4 <;>
      cases x.getLsbD 3 <;> cases y.getLsbD 3 <;> rfl
  unfold downward
  rw [eq, BitVec.or_assoc, ← BitVec.or_assoc y, BitVec.or_comm y (implied x),
    BitVec.or_assoc, BitVec.or_assoc]

def empty : Lower := ⟨0, false, false⟩

def join (a b : Lower) : Lower :=
  ⟨canonical (a.scalars ||| b.scalars), a.unit || b.unit, a.range || b.range⟩

inductive Tag where
  | scalar (i : Nat)
  | unit
  | range

def Has (a : Lower) : Tag → Prop
  | .scalar i => (downward a.scalars).getLsbD i
  | .unit => a.unit
  | .range => a.range

def Normal (a : Lower) := canonical a.scalars = a.scalars

theorem normal_empty : empty.Normal := rfl

theorem normal_join (a b : Lower) : (a.join b).Normal := by
  have idempotent (x : Mask) : canonical (canonical x) = canonical x := by
    rw [← canonical_down (canonical x), down_canonical, canonical_down]
  exact idempotent _

theorem has_empty (tag : Tag) : ¬empty.Has tag := by
  cases tag with
  | scalar i =>
    change ¬ (0#8).getLsbD i = true
    simp
  | unit | range => simp [Has, empty]

theorem has_join (a b : Lower) (tag : Tag) :
    (a.join b).Has tag ↔ a.Has tag ∨ b.Has tag := by
  cases tag with
  | scalar i =>
    simp only [Has, join, down_canonical, down_or, BitVec.getLsbD_or, Bool.or_eq_true_iff]
  | unit | range => exact Bool.or_eq_true_iff

theorem equal {a b : Lower} (ha : a.Normal) (hb : b.Normal)
    (same : ∀ tag, a.Has tag ↔ b.Has tag) : a = b := by
  have bits : downward a.scalars = downward b.scalars :=
    BitVec.eq_of_getLsbD_eq fun i _ => Bool.eq_iff_iff.mpr (same (.scalar i))
  have masks := congrArg canonical bits
  rw [canonical_down, canonical_down, ha, hb] at masks
  have unit : a.unit = b.unit := Bool.eq_iff_iff.mpr (same .unit)
  have range : a.range = b.range := Bool.eq_iff_iff.mpr (same .range)
  cases a
  cases b
  simp_all

end Lower
end Yulang.UnifiedInference.SccProjection.Region
