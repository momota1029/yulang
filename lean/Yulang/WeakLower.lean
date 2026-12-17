import Yulang.PackedReach
import Yulang.SccFinishOrder
import Yulang.UpperJudgment

/-!
# The lower bounds seen before fixing any weak dictionary

Every receiver asks one question about the original graph. A producer
can contribute to many receivers. Scatter ten independent bits once on
the reverse graph, and canonicalize only after reading the answer.
The reference path judgment is independent of stored masks and worklists.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakDisplays

open Region (Lower)
open Kosaraju (reverse reverse_bounded reverse_path)

abbrev Mask := BitVec 10

def encode (a : Lower) : Mask :=
  BitVec.ofBool a.range ++ BitVec.ofBool a.unit ++ a.scalars

def raw (x : Mask) : Lower := ⟨x.setWidth 8,x.getLsbD 8,x.getLsbD 9⟩
def decode (x : Mask) := (raw x).join Lower.empty

theorem unpack (a : Lower) : raw (encode a) = a := by
  have check : ∀ (s : BitVec 8) (u r : Bool), raw (encode ⟨s,u,r⟩) = ⟨s,u,r⟩ :=
    by decide +kernel
  exact check a.scalars a.unit a.range

theorem decoded (x : Mask) (t : Lower.Tag) : (decode x).Has t ↔ (raw x).Has t := by
  simp [decode,Lower.has_join,Lower.has_empty]

theorem distribute (x y : Mask) (t : Lower.Tag) :
    (raw (x ||| y)).Has t ↔ (raw x).Has t ∨ (raw y).Has t := by
  have same : decode (x ||| y) = (raw x).join (raw y) := by
    simp [decode,raw,Lower.join,Lower.empty,BitVec.setWidth_or]
  rw [← decoded,same,Lower.has_join]

def Emits (g : Graph) (low : Nat → Lower) (i : Nat) (t : Lower.Tag) :=
  ∃ j, j < g.size ∧ Path g i j ∧ (low j).Has t

def lower (g : Graph) (low : Nat → Lower) :=
  (Packed.solve (reverse g) (encode ∘ low)).table

def supply (words : Array Mask) (i : Nat) :=
  decode (Packed.read words i)

private def gather (low : Nat → Lower) (js : List Nat) : Mask :=
  js.foldr (fun i w => encode (low i) ||| w) 0

private theorem lookup (low : Nat → Lower) (js : List Nat) (k : Nat) :
    (gather low js).getLsbD k ↔ ∃ j ∈ js, (encode (low j)).getLsbD k := by
  induction js with
  | nil => simp [gather]
  | cons j js ih =>
    change (encode (low j) ||| gather low js).getLsbD k ↔ _
    simp [ih,BitVec.getLsbD_or]

private theorem collective (low : Nat → Lower) (js : List Nat) (t : Lower.Tag) :
    (raw (gather low js)).Has t ↔ ∃ j ∈ js, (low j).Has t := by
  induction js with
  | nil =>
    rw [show raw (gather low []) = Lower.empty from (by unfold gather; simp; decide)]
    simp [Lower.has_empty]
  | cons j js ih =>
    change (raw (encode (low j) ||| gather low js)).Has _ ↔ _
    simp [distribute,unpack,ih]

variable {g : Graph} (ok : Bounded g) (low : Nat → Lower)

theorem normal (words : Array Mask) (i : Nat) : (supply words i).Normal :=
  Lower.normal_join ..

include ok in
theorem supply_iff (i : Nat) (t : Lower.Tag) :
    (supply (lower g low) i).Has t ↔ Emits g low i t := by
  classical
  let js := (List.range g.size).filter fun j => decide (Path g i j)
  have eq : Packed.read (lower g low) i = gather low js := by
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    apply Bool.eq_iff_iff.mpr
    rw [lower,Packed.solve_iff (reverse_bounded ok),lookup]
    simp [Packed.Has,reverse_path ok,js,and_assoc,and_comm]
  rw [supply,eq,decoded,collective]
  simp [js,Emits,and_assoc]

include ok in
theorem cost :
    ∃ m, m ≤ g.size + 10 * Local.arcCount g ∧
      Packed.Finishes (reverse g) (Packed.initial (reverse g) (encode ∘ low)) m
        (Packed.solve (reverse g) (encode ∘ low)) := by
  obtain ⟨m,lim,fin⟩ := Packed.linear (reverse_bounded ok) (encode ∘ low)
  have count : Local.arcCount (reverse g) = Local.arcCount (Components.transpose g) := by
    simp [Local.arcCount,reverse,Function.comp_def]
  rw [Kosaraju.reverse_size,count] at lim
  have := Local.transpose_le g
  exact ⟨m,by omega,fin⟩

end Yulang.UnifiedInference.SccProjection.WeakDisplays
