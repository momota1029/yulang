import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Certificate599

/-! Exact S2 audit of supplied certificate records, not language
diagnostics. Losing a prefix or a field is not rejection by K2. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)
open S1.File596 S1.Frame597

inductive PrefixField where
  | callOrdinal | ordinaryOrigins | intervalEdges | equationAddresses
  | intervalAddresses | prewritingSteps | outputReservations
  deriving DecidableEq, Repr

def orderedPrefixFields : List PrefixField :=
  [.callOrdinal,.ordinaryOrigins,.intervalEdges,.equationAddresses,
   .intervalAddresses,.prewritingSteps,.outputReservations]

def fieldDiffers (r p : Prefix) : PrefixField → Bool
  | .callOrdinal => decide (r.callOwner ≠ p.callOwner)
  | .ordinaryOrigins => decide (r.rows ≠ p.rows)
  | .intervalEdges => decide (r.edges ≠ p.edges)
  | .equationAddresses => decide (r.eqAddresses ≠ p.eqAddresses)
  | .intervalAddresses => decide (r.edgeAddresses ≠ p.edgeAddresses)
  | .prewritingSteps => decide (r.preSteps ≠ p.preSteps)
  | .outputReservations => decide (r.reservations ≠ p.reservations)

def firstDifferentField (claim reference : Prefix) : Option PrefixField :=
  orderedPrefixFields.find? (fieldDiffers claim reference)

theorem first_different_field_none_iff_exact_record {p r : Prefix} :
    firstDifferentField p r = none ↔ p = r := by
  unfold firstDifferentField
  rw [List.find?_eq_none]
  constructor
  · intro h
    have hc : p.callOwner = r.callOwner := by
      simpa [fieldDiffers] using h .callOrdinal (by simp [orderedPrefixFields])
    have ho : p.rows = r.rows := by
      simpa [fieldDiffers] using h .ordinaryOrigins (by simp [orderedPrefixFields])
    have hi : p.edges = r.edges := by
      simpa [fieldDiffers] using h .intervalEdges (by simp [orderedPrefixFields])
    have he : p.eqAddresses = r.eqAddresses := by
      simpa [fieldDiffers] using h .equationAddresses (by simp [orderedPrefixFields])
    have ha : p.edgeAddresses = r.edgeAddresses := by
      simpa [fieldDiffers] using h .intervalAddresses (by simp [orderedPrefixFields])
    have ht : p.preSteps = r.preSteps := by
      simpa [fieldDiffers] using h .prewritingSteps (by simp [orderedPrefixFields])
    have hr : p.reservations = r.reservations := by
      simpa [fieldDiffers] using h .outputReservations (by simp [orderedPrefixFields])
    cases p; cases r
    simp only [Prefix.mk.injEq]
    exact ⟨hc,ho,hi,he,ha,ht,hr⟩
  · rintro rfl f _
    cases f <;> simp [fieldDiffers]

theorem first_different_field_iff_earlier_fields_all_agree {p r : Prefix} {k : PrefixField} :
    firstDifferentField p r = some k ↔ fieldDiffers p r k ∧
      ∃ a z, orderedPrefixFields = a ++ k :: z ∧ ∀ d ∈ a, !(fieldDiffers p r d) :=
  List.find?_eq_some_iff_append

inductive PrefixAudit where
  | notCanonical
  | notCall
  | differsAt (field : PrefixField)
  | exact
  deriving DecidableEq, Repr

def auditWrittenRecord (p r : Prefix) : PrefixAudit :=
  match firstDifferentField p r with
  | none => .exact
  | some k => .differsAt k

theorem audit_written_record_exact_iff {p r : Prefix} :
    auditWrittenRecord p r = .exact ↔ p = r := by
  rw [←first_different_field_none_iff_exact_record]
  cases h : firstDifferentField p r <;> simp [auditWrittenRecord,h]

/-- An original-file entry to the audit. Reported reasons concern the
raw certificate fields; there is no language-level outcome in the type. -/
def auditOriginalPrefix (b : ByteArray) (q : Nat) (claim : Prefix) : PrefixAudit :=
  match recoverLexicalTransfer b with
  | none => .notCanonical
  | some t =>
    match t.file.rows[q]? with
    | none => .notCall
    | some s =>
      match s.value with
      | .call c => auditWrittenRecord claim (writtenPrefixRecord t.file q c s)
      | _ => .notCall

theorem audit_original_exact_iff_existing_check {b : ByteArray} {q : Nat} {r : Prefix} :
    auditOriginalPrefix b q r = .exact ↔ checkPrefix b q r = true := by
  cases h : recoverLexicalTransfer b with
  | none => simp [auditOriginalPrefix,checkPrefix,lowerOriginal,h]
  | some t =>
    cases atPos : t.file.rows[q]? with
    | none => simp [auditOriginalPrefix,checkPrefix,lowerOriginal,h,atPos]
    | some s =>
      cases tag : s.value <;> simp [auditOriginalPrefix,h,atPos,tag,checkPrefix,lowerOriginal]
      next c =>
        have already : ExactPrefix t.file q c (makePrefix t q s c) :=
          exact_original_prefix_from_one_lexical_transfer h atPos tag
        have concrete := exact_prefix_equals_written_record_at_its_actual_row already atPos
        rw [audit_written_record_exact_iff,concrete]
        exact eq_comm

theorem any_reported_field_error_is_not_a_positive_original_check
    {b : ByteArray} {q : Nat} {p : Prefix} {field : PrefixField}
    (bad : auditOriginalPrefix b q p = .differsAt field) :
    checkPrefix b q p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have clean := (audit_original_exact_iff_existing_check).mpr ok
  rw [bad] at clean
  cases clean

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
