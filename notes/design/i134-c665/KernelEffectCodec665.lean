import CanonicalRows665
import Yulang.Effects

namespace Dots.I134.C665
open Yulang.Effects Dots.I134.C664

abbrev SourceEffect := EffectKey FamilyAddress String
abbrev ShippedEffect := EffectKey (Nat × Nat) Nat

def packEffect (k : SourceEffect) : ShippedEffect :=
  ⟨addressCode k.family, encoded k.arguments⟩

def unpackEffect (k : ShippedEffect) : Option SourceEffect := do
  let family ← decodeAddress k.family
  let args ← decodeRow k.arguments
  return ⟨family,args⟩

theorem unpack_pack_effect (k : SourceEffect) :
    unpackEffect (packEffect k) = some k := by
  cases k
  simp [unpackEffect,packEffect,decode_address_exact,decodeRow_of_encoded]

theorem unpack_effect_sound (k : ShippedEffect) (p : SourceEffect)
    (h : unpackEffect k = some p) : packEffect p = k := by
  cases k with
  | mk f args =>
    cases ef : decodeAddress f with
    | none => simp [unpackEffect,ef] at h
    | some fam =>
      cases ea : decodeRow args with
      | none => simp [unpackEffect,ef,ea] at h
      | some vals =>
        simp [unpackEffect,ef,ea] at h
        subst p
        have arg := decodeRow_to_encoded args vals ea
        have family : addressCode fam = f := by
          rcases f with ⟨a,b⟩
          cases e1 : decodeLabel a with
          | none => simp [decodeAddress, e1] at ef
          | some path =>
            cases e2 : decodeLabel b with
            | none => simp [decodeAddress, e1, e2] at ef
            | some spelling =>
              simp [decodeAddress,e1,e2] at ef
              subst fam
              exact Prod.ext ((decodeLabel_exact _ _).mp e1) ((decodeLabel_exact _ _).mp e2)
        simp [packEffect, family, arg]

theorem pack_effect_injective : Function.Injective packEffect := by
  intro k l h
  have t := congrArg unpackEffect h
  simpa only [unpack_pack_effect,Option.some.injEq] using t

def packOccurrence (o : Occurrence SourceEffect) : Occurrence ShippedEffect :=
  ⟨packEffect o.key,o.barriers⟩

def unpackOccurrence (o : Occurrence ShippedEffect) : Option (Occurrence SourceEffect) := do
  let k ← unpackEffect o.key
  return ⟨k,o.barriers⟩

theorem unpack_pack_occurrence (o : Occurrence SourceEffect) :
    unpackOccurrence (packOccurrence o) = some o := by
  cases o
  simp [unpackOccurrence,packOccurrence,unpack_pack_effect]

theorem pack_occurrence_injective : Function.Injective packOccurrence := by
  intro a b h
  have j := congrArg unpackOccurrence h
  simpa only [unpack_pack_occurrence,Option.some.injEq] using j

abbrev SourceEffects := Yulang.Effects.Row SourceEffect

theorem row_subset_preserved (a b : SourceEffects) :
    Yulang.Effects.RowSubset (a.map packOccurrence) (b.map packOccurrence) ↔
      Yulang.Effects.RowSubset a b := by
  constructor
  · intro h o ho
    obtain ⟨other, belongs, eql⟩ := List.mem_map.mp (h _ (List.mem_map.mpr ⟨o,ho,rfl⟩))
    have e := pack_occurrence_injective eql
    exact e ▸ belongs
  · intro h o ho
    obtain ⟨old,ho',rfl⟩ := List.mem_map.mp ho
    exact List.mem_map.mpr ⟨old,h old ho',rfl⟩

theorem capture_condition_exact (h : List SourceEffect) (o : Occurrence SourceEffect) :
    Capturable (h.map packEffect) (packOccurrence o) ↔ Capturable h o := by
  unfold Capturable
  change (packEffect o.key ∈ h.map packEffect ∧ o.barriers = []) ↔
      (o.key ∈ h ∧ o.barriers = [])
  constructor
  · rintro ⟨hm,hs⟩
    obtain ⟨other,hm',eq⟩ := List.mem_map.mp hm
    exact ⟨pack_effect_injective eq ▸ hm',hs⟩
  · rintro ⟨hm,hs⟩
    exact ⟨List.mem_map.mpr ⟨o.key,hm,rfl⟩,hs⟩

theorem captured_exports (h : List SourceEffect) (r : SourceEffects) :
    captured (h.map packEffect) (r.map packOccurrence) =
      (captured h r).map packOccurrence := by
  unfold captured
  rw [List.filter_map]
  congr 1
  congr 1
  funext o
  change decide (Capturable (h.map packEffect) (packOccurrence o)) = decide (Capturable h o)
  simp only [capture_condition_exact]

theorem residual_exports (h : List SourceEffect) (r : SourceEffects) :
    residual (h.map packEffect) (r.map packOccurrence) =
      (residual h r).map packOccurrence := by
  unfold residual
  rw [List.filter_map]
  congr 1
  congr 1
  funext o
  change (!decide (Capturable (h.map packEffect) (packOccurrence o))) = !decide (Capturable h o)
  simp only [capture_condition_exact]

theorem releases_export (scope : Nat) (r : SourceEffects) :
    release scope (r.map packOccurrence) = (release scope r).map packOccurrence := by
  simp [release,List.map_map,Function.comp_def,packOccurrence,releaseOccurrence]

def codePermission (p : SourceEffect → Bool) (k : ShippedEffect) : Bool :=
  (unpackEffect k).any p

theorem protect_exports (scope : Nat) (p : SourceEffect → Bool) (r : SourceEffects) :
    protect scope (codePermission p) (r.map packOccurrence) =
      (protect scope p r).map packOccurrence := by
  simp [protect,List.map_map,Function.comp_def,packOccurrence,protectOccurrence,
    codePermission,unpack_pack_effect]

#print axioms unpack_pack_effect
#print axioms unpack_effect_sound
#print axioms pack_effect_injective
#print axioms unpack_pack_occurrence
#print axioms pack_occurrence_injective
#print axioms row_subset_preserved
#print axioms capture_condition_exact
#print axioms captured_exports
#print axioms residual_exports
#print axioms releases_export
#print axioms protect_exports
end Dots.I134.C665
