import ItemExtent666
import Yulang.I137C662Observer

namespace Dots.I137.C666.Extent
open I137Observer662

theorem prefix_width_le (parts : List String) (n : Nat) :
    size (parts.take n) ≤ size parts := by
  have h := size_append (parts.take n) (parts.drop n)
  rw [List.take_append_drop] at h
  omega

theorem remaining_point_inside_valid_item (parts : List String) (n : Nat) (body : String)
    (origin : Nat) (ext : Extent) (h : fromParts parts n body origin = some ext) :
    ext.physical.lo ≤ ext.remaining.lo ∧
      ext.remaining.lo ≤ ext.remaining.hi ∧
      ext.remaining.hi = ext.payload.lo ∧ ext.payload.hi = ext.physical.hi := by
  by_cases fg : n ≤ parts.length ∧ size parts + body.utf8ByteSize ≤ origin
  · rw [fromParts,ite_eq_left fg,Option.some.injEq] at h
    subst ext
    have hp := prefix_width_le parts n
    dsimp
    omega
  · simp [fromParts,fg] at h

def missingAtPoint (owner : Option Nat) (p : Nat) : Recovery :=
  ⟨owner,⟨p,p⟩⟩

/-- For the ordinary known Item branch, a zero-width recovery in even the
last owned position touches the enclosing source window. This does not model
a different pending-fence boundary coordinate. -/
theorem zero_marker_in_item_interferes (target : Span) (ord : Nat) (owner : Option Nat)
    (parts : List String) (n : Nat) (body : String) (origin : Nat) (ext : Extent)
    (read : fromParts parts n body origin = some ext)
    (coversLo : target.lo ≤ ext.physical.lo) (coversHi : ext.physical.hi ≤ target.hi) :
    Interferes target ord (missingAtPoint owner ext.remaining.lo) := by
  have inside := remaining_point_inside_valid_item parts n body origin ext read
  apply Or.inr
  apply Or.inl
  change ext.remaining.lo = ext.remaining.lo ∧ target.lo ≤ ext.remaining.lo ∧
    ext.remaining.lo ≤ target.hi
  have hp : ext.payload.lo ≤ ext.payload.hi := by
    by_cases ok : n ≤ parts.length ∧ size parts+body.utf8ByteSize ≤ origin
    · rw [fromParts,ite_eq_left ok,Option.some.injEq] at read
      subst ext
      dsimp
      omega
    · simp [fromParts,ok] at read
  exact ⟨rfl,by omega,by omega⟩

theorem whole_window_ordinary_missing_rejects
    (target : Span) (ord : Nat) (owner : Option Nat) (pref tail : List Recovery)
    (parts : List String) (n : Nat) (body : String) (origin : Nat) (ext : Extent)
    (read : fromParts parts n body origin = some ext)
    (coversLo : target.lo ≤ ext.physical.lo) (coversHi : ext.physical.hi ≤ target.hi) :
    recoverySafe (some (pref ++ missingAtPoint owner ext.remaining.lo :: tail))
      target ord = false := by
  cases e : recoverySafe (some (pref ++ missingAtPoint owner ext.remaining.lo :: tail))
      target ord
  · rfl
  · obtain ⟨rr, hr, safe⟩ := (recovery_safe_iff _ _ _).mp e
    cases hr
    have mem : missingAtPoint owner ext.remaining.lo ∈
        pref ++ missingAtPoint owner ext.remaining.lo :: tail := by simp
    exact False.elim (safe _ mem (zero_marker_in_item_interferes target ord owner parts n body
      origin ext read coversLo coversHi))

/-- Restricting the tested range to the payload instead of the complete
caller window can change a real yes/no premise, even without moving bytes. -/
theorem narrowed_payload_can_miss_leading_recovery :
    recoverySafe (some [missingAtPoint none 1191]) ⟨1191,1196⟩ 7 = false ∧
    recoverySafe (some [missingAtPoint none 1191]) ⟨1192,1196⟩ 7 = true ∧
    recoverySafe (some [missingAtPoint none 1192]) ⟨1192,1196⟩ 7 = false := by decide

#print axioms prefix_width_le
#print axioms remaining_point_inside_valid_item
#print axioms zero_marker_in_item_interferes
#print axioms whole_window_ordinary_missing_rejects
#print axioms narrowed_payload_can_miss_leading_recovery

end Dots.I137.C666.Extent
