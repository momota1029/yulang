import Yulang.GeneralDeclarativeI65I74SurfaceJointLeast590

/-! The literal label key is a lossless positional byte encoding.
No parser option, new Unicode normalization, or name-equivalence
relation is introduced by this lemma. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes

def reversedByteKey : List UInt8 → Nat
  | [] => 0
  | b::more => 257 * reversedByteKey more + b.toNat + 1

private theorem reversedByteKey_of_reverse (l : List UInt8) :
    reversedByteKey l.reverse = l.foldl (fun n b => 257*n + b.toNat + 1) 0 := by
  have general (r : List UInt8) :
      reversedByteKey r = r.reverse.foldl (fun n b => 257*n + b.toNat + 1) 0 := by
    induction r with
    | nil => rfl
    | cons b more ih => simp [reversedByteKey,List.reverse_cons,List.foldl_append,ih]
  simpa only [List.reverse_reverse] using general l.reverse

private theorem reversedByteKey_is_injective : Function.Injective reversedByteKey := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b with
    | nil => rfl
    | cons d more =>
      simp only [reversedByteKey] at eq
      omega
  | cons a l ih =>
    intro b eq
    cases b with
    | nil =>
      simp only [reversedByteKey] at eq
      omega
    | cons b r =>
      have hA := UInt8.toNat_lt a
      have hB := UInt8.toNat_lt b
      change 257 * reversedByteKey l + a.toNat + 1 =
        257 * reversedByteKey r + b.toNat + 1 at eq
      have digit : a.toNat = b.toNat := by omega
      have suffix : reversedByteKey l = reversedByteKey r := by omega
      have heads := UInt8.toNat_inj.mp digit
      rw [heads,ih suffix]

theorem literal_field_key_is_injective : Function.Injective labelKey := by
  intro a b eq
  have repr (s : String) :
      labelKey s = reversedByteKey s.toByteArray.data.toList.reverse := by
    rw [reversedByteKey_of_reverse,Array.foldl_toList]
    rfl
  rw [repr a,repr b] at eq
  have xs := congrArg List.reverse (reversedByteKey_is_injective eq)
  simp only [List.reverse_reverse] at xs
  apply String.toByteArray_inj.mp
  have raw := congrArg List.toArray xs
  simp only [Array.toArray_toList] at raw
  cases a
  cases b
  rename_i aB va bB vb
  cases aB
  cases bB
  cases raw
  rfl

/-- A width observation sound for the finite structural proof rules,
including unions and intersections. It is not a new type-check rule. -/
def RequiresField (label : Nat) : StructuralBase.Ty Unit → Prop
  | .bottom => True
  | .union a b => RequiresField label a ∧ RequiresField label b
  | .inter a b => RequiresField label a ∨ RequiresField label b
  | .record k p rest => ∃ v, (StructuralBase.Ty.record k p rest).lookup label = some v
  | _ => False

private theorem required_field_on_record {t : StructuralBase.Ty Unit} (shape : StructuralBase.IsRecord t)
    (label : Nat) : RequiresField label t ↔ ∃ v, t.lookup label = some v := by
  cases shape <;> simp [RequiresField,StructuralBase.Ty.lookup]

theorem finite_subtype_preserves_required_field {x y : StructuralBase.Ty Unit}
    (h : StructuralBase.Subtype rowLe x y) (label : Nat) :
    RequiresField label y → RequiresField label x := by
  induction h with
  | refl => exact id
  | trans _ _ first second => exact fun m => first (second m)
  | bottom => exact fun _ => True.intro
  | top => exact False.elim
  | unionLeft => exact And.left
  | unionRight => exact And.right
  | unionElim _ _ l r => exact fun m => ⟨l m,r m⟩
  | interLeft => exact Or.inl
  | interRight => exact Or.inr
  | interIntro _ _ l r => exact fun m => m.elim l r
  | pair => exact False.elim
  | variant => exact False.elim
  | arrow => exact False.elim
  | record xs ys width fields _ =>
    intro h
    obtain ⟨v,loc⟩ := (required_field_on_record ys label).mp h
    exact (required_field_on_record xs label).mpr (width _ _ loc)

theorem distinct_written_fields_separate_independent_loop_types (left right : String)
    (different : left ≠ right) :
    ¬ Across (explicitLoop (labelKey left)) () (explicitLoop (labelKey right)) () := by
  intro comparison
  have sep : labelKey right ≠ labelKey left := fun e => different (literal_field_key_is_injective e.symm)
  have read := finite_subtype_preserves_required_field (comparison 0) (labelKey right) (by
    exact ⟨.bottom,by simp [observe]⟩)
  simp [explicitLoop,observe,Layer.eval,RequiresField,StructuralBase.Ty.lookup,sep] at read

theorem literal_rename_cannot_be_hidden_by_the_actual_bottom_instances
    (a b : ValueComponent) (left right : String)
    (la : a.nextLabel = labelKey left) (lb : b.nextLabel = labelKey right)
    (different : left ≠ right) (i j : Fin 3) :
    ¬ Across (bottomInstantiation (fromKnownCache a)) (.inl i)
      (bottomInstantiation (fromKnownCache b)) (.inl j) := by
  intro read
  apply distinct_written_fields_separate_independent_loop_types left right different
  rw [←la,←lb]
  intro d
  exact .trans ((all_bottom_slots_observe_the_identical_recursive_value a i).2 d)
    (.trans (read d) ((all_bottom_slots_observe_the_identical_recursive_value b j).1 d))

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
