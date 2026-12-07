import Yulang.I143BaseUnionOrder689

/-! Quotient-free canonical masks for observed primitive type unions.
All semantically equivalent permutations, repetitions and singleton
unions receive the same key after grounding; unrelated declarations do
not share keys. -/
namespace Yulang.I143.C689.BaseUnionCode
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.Inference (Base)
open Common (Ty Equivalent)
open BaseUnionOrder (ty term)
open Core.PresenceGeneration (TyTerm)

structure Mask where
  integer : Bool
  string : Bool
  boolean : Bool
  unit : Bool
  deriving DecidableEq

def Mask.has (m : Mask) : Base → Bool
  | .int => m.integer
  | .str => m.string
  | .bool => m.boolean
  | .unit => m.unit

def Mask.items (m : Mask) : List Base := GroundProfile.bases.filter m.has
def Mask.ty (m : Mask) : Ty := BaseUnionOrder.ty m.items
def Mask.term (m : Mask) : TyTerm Empty := BaseUnionOrder.term m.items

def mask (xs : List Base) : Mask :=
  ⟨decide (.int ∈ xs),decide (.str ∈ xs),decide (.bool ∈ xs),decide (.unit ∈ xs)⟩

theorem items_exact (m : Mask) (b : Base) : b ∈ m.items ↔ m.has b = true := by
  rw [Mask.items,List.mem_filter]
  exact ⟨And.right,fun h => ⟨GroundProfile.all_bases b,h⟩⟩

theorem roundtrip_membership (xs : List Base) (b : Base) : b ∈ (mask xs).items ↔ b ∈ xs := by
  rw [items_exact]
  cases b <;> simp [mask,Mask.has]

theorem canonical_semantic (xs : List Base) : Equivalent (mask xs).ty (ty xs) :=
  (BaseUnionOrder.same_members_iff _ _).mpr (roundtrip_membership xs)

theorem extensional (a b : Mask) (all : ∀ t, a.has t = b.has t) : a = b := by
  have x := all .int
  have y := all .str
  have z := all .bool
  have w := all .unit
  cases a; cases b
  congr

theorem semantic_iff (a b : Mask) : Equivalent a.ty b.ty ↔ a = b := by
  constructor
  · intro h
    have all := (BaseUnionOrder.same_members_iff _ _).mp h
    apply extensional
    intro t
    have eq := (items_exact a t).symm.trans ((all t).trans (items_exact b t))
    exact Bool.eq_iff_iff.mpr eq
  · rintro rfl
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def bit : Bool → Nat | false => 0 | true => 1
def Mask.number (a : Mask) : Nat :=
  bit a.integer + 2*bit a.string + 4*bit a.boolean + 8*bit a.unit

private theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide
private theorem bit_inj (a b : Bool) (h : bit a = bit b) : a = b := by cases a <;> cases b <;> first | rfl | contradiction

theorem number_bound (a : Mask) : a.number < 16 := by
  have a0 := bit_le a.integer
  have a1 := bit_le a.string
  have a2 := bit_le a.boolean
  have a3 := bit_le a.unit
  unfold Mask.number
  omega

theorem number_inj (a b : Mask) (h : a.number = b.number) : a = b := by
  have a0 := bit_le a.integer
  have a1 := bit_le a.string
  have a2 := bit_le a.boolean
  have a3 := bit_le a.unit
  have b0 := bit_le b.integer
  have b1 := bit_le b.string
  have b2 := bit_le b.boolean
  have b3 := bit_le b.unit
  unfold Mask.number at h
  have x : bit a.integer = bit b.integer := by omega
  have y : bit a.string = bit b.string := by omega
  have z : bit a.boolean = bit b.boolean := by omega
  have w : bit a.unit = bit b.unit := by omega
  have ex := bit_inj _ _ x
  have ey := bit_inj _ _ y
  have ez := bit_inj _ _ z
  have ew := bit_inj _ _ w
  cases a; cases b
  congr

structure KeyClass where
  declaration : Nat
  value : Mask
  deriving DecidableEq

def KeyClass.key (c : KeyClass) : Nat := 16*c.declaration + c.value.number

theorem key_inj (a b : KeyClass) (same : a.key = b.key) : a = b := by
  have x := number_bound a.value
  have y := number_bound b.value
  unfold KeyClass.key at same
  have decl : a.declaration = b.declaration := by omega
  have val : a.value.number = b.value.number := by omega
  have eq := number_inj _ _ val
  cases a; cases b
  congr

def specialise (v : Fin n → Mask) (r : SymbolicCenter.Ref n) : KeyClass := ⟨r.declaration,v r.center⟩

theorem faithful (v : Fin n → Mask) (x y : SymbolicCenter.Ref n) :
    (specialise v x).key = (specialise v y).key ↔ SymbolicCenter.GroundMatch (fun k => (v k).ty) x y := by
  constructor
  · intro h
    have eq := key_inj _ _ h
    exact ⟨congrArg KeyClass.declaration eq,(semantic_iff _ _).mpr (congrArg KeyClass.value eq)⟩
  · rintro ⟨decl,type⟩
    have eq := (semantic_iff _ _).mp type
    simp [specialise,decl,eq]

end Yulang.I143.C689.BaseUnionCode
