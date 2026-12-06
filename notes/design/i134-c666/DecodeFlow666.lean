import FlowReceipt666

namespace Dots.I134.C666
open Dots.I134.C665 Yulang.Effects Yulang.RowFlowSchemes

def unpackRow (r : Yulang.Effects.Row ShippedEffect) : Option SourceEffects :=
  r.mapM unpackOccurrence

theorem unpack_code_occurrence_sound (code : Occurrence ShippedEffect)
    (source : Occurrence SourceEffect) (h : unpackOccurrence code = some source) :
    packOccurrence source = code := by
  cases code with
  | mk k barriers =>
    cases q : unpackEffect k with
    | none => simp [unpackOccurrence,q] at h
    | some v =>
      simp [unpackOccurrence,q] at h
      subst source
      simp [packOccurrence,unpack_effect_sound k v q]

theorem unpack_occurrence_row_roundtrip (source : SourceEffects) :
    unpackRow (source.map packOccurrence) = some source := by
  induction source with
  | nil => rfl
  | cons h t ih =>
    simp [unpackRow,List.mapM_cons,unpack_pack_occurrence] at ih ⊢
    rw [ih]
    rfl

theorem unpack_occurrence_row_sound (code : Yulang.Effects.Row ShippedEffect)
    (source : SourceEffects) (h : unpackRow code = some source) :
    source.map packOccurrence = code := by
  induction code generalizing source with
  | nil =>
    have q : ([] : SourceEffects) = source := Option.some.inj h
    subst source
    rfl
  | cons k tail ih =>
    have step : unpackRow (k::tail) =
        (do let a ← unpackOccurrence k; let rest ← unpackRow tail; pure (a::rest)) := by
      simp [unpackRow,List.mapM_cons]
    rw [step] at h
    cases q : unpackOccurrence k with
    | none => simp [q] at h
    | some origin =>
      cases t : unpackRow tail with
      | none => simp [q,t] at h
      | some decoded =>
        simp [q,t] at h
        subst source
        simp only [List.map_cons,unpack_code_occurrence_sound k origin q,ih decoded t]

theorem unpack_row_iff (code : Yulang.Effects.Row ShippedEffect) (source : SourceEffects) :
    unpackRow code = some source ↔ source.map packOccurrence = code := by
  exact ⟨unpack_occurrence_row_sound _ _,fun h => h ▸ unpack_occurrence_row_roundtrip source⟩

def validateValuation (code : Valuation n (Yulang.Effects.Row ShippedEffect)) : Bool :=
  (List.finRange n).all (fun i => (unpackRow (code i)).isSome)

theorem validated_iff_image (code : Valuation n (Yulang.Effects.Row ShippedEffect)) :
    validateValuation code = true ↔
      ∃ source : Valuation n SourceEffects, packRows source = code := by
  constructor
  · intro h
    have every : ∀ i, (unpackRow (code i)).isSome = true := by
      intro i
      exact List.all_eq_true.mp h i (List.mem_finRange i)
    let src : Valuation n SourceEffects := fun i => (unpackRow (code i)).get (every i)
    refine ⟨src,?_⟩
    funext i
    have eq : unpackRow (code i) = some (src i) := by
      exact (Option.some_get (every i)).symm
    exact (unpack_row_iff _ _).mp eq
  · rintro ⟨source,rfl⟩
    apply List.all_eq_true.mpr
    intro i _
    simp [packRows,unpack_occurrence_row_roundtrip]

/-- The domain of the row-flow transport is executable. In particular the
proof never interprets ill-formed keys by silently dropping an unused slot. -/
theorem model_certificate_iff (p : Problem n)
    (code : Valuation n (Yulang.Effects.Row ShippedEffect)) :
    validateValuation code = true ∧ Models (rowAlgebra ShippedEffect) p code ↔
    ∃ source : Valuation n SourceEffects,
      packRows source = code ∧ Models (rowAlgebra SourceEffect) p source := by
  constructor
  · rintro ⟨valid, holds⟩
    obtain ⟨source, enc⟩ := (validated_iff_image _).mp valid
    exact ⟨source,enc,(models_pack _ _).mp (enc.symm ▸ holds)⟩
  · rintro ⟨source,rfl,holds⟩
    exact ⟨(validated_iff_image _).mpr ⟨source,rfl⟩,(models_pack _ _).mpr holds⟩

def modelsCheck (p : Problem n) (v : Valuation n (Yulang.Effects.Row ShippedEffect)) : Bool :=
  p.all (fun edge =>
    let l := eval (rowAlgebra ShippedEffect) v edge.1
    let u := eval (rowAlgebra ShippedEffect) v edge.2
    l.all u.contains)

theorem models_check_exact (p : Problem n) (v : Valuation n (Yulang.Effects.Row ShippedEffect)) :
    modelsCheck p v = true ↔ Models (rowAlgebra ShippedEffect) p v := by
  unfold modelsCheck Models Constraint.Holds
  simp only [List.all_eq_true,List.contains_iff_mem]
  rfl

def acceptCertificate (p : Problem n) (v : Valuation n (Yulang.Effects.Row ShippedEffect)) : Bool :=
  validateValuation v && modelsCheck p v

theorem accept_certificate_exact (p : Problem n) (v : Valuation n (Yulang.Effects.Row ShippedEffect)) :
    acceptCertificate p v = true ↔
      ∃ source : Valuation n SourceEffects,
        packRows source = v ∧ Models (rowAlgebra SourceEffect) p source := by
  rw [acceptCertificate,Bool.and_eq_true,models_check_exact,model_certificate_iff]

#print axioms unpack_code_occurrence_sound
#print axioms unpack_occurrence_row_roundtrip
#print axioms unpack_occurrence_row_sound
#print axioms unpack_row_iff
#print axioms validated_iff_image
#print axioms model_certificate_iff
#print axioms models_check_exact
#print axioms accept_certificate_exact

end Dots.I134.C666
