import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Execute601

/-! A checked erasure for ordinary valuation only. An associated
expectation is not an input to that valuation; source readback still
retains the original bytes, exact positions and output reservations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (RecBinder key labelKey listKey returned receiverType itemType)
open CommonNominalFullCarrier (nominal Ty)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans eqv_symm)
open S1 S1.File596
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

abbrev ItemShape := Nat ⊕ (Nat × String)

def shapeItem : ItemOrigin → ItemShape
  | .named i _ _ => .inl i
  | .recursive i r => .inr (i,r.field)

def shapeRow (x : Nat × RecBinder) : Nat × String := (x.1,x.2.field)

structure OrdinaryFootprint where
  call : Nat
  recs : List (Nat × String)
  item : ItemShape

def footprint (s : Scheme) : OrdinaryFootprint :=
  ⟨s.originalPrefix.callOwner,s.recs.map shapeRow,shapeItem s.item⟩

def footprintItem (p : Assignment) : ItemShape → Ty
  | .inl i => nominal (key i) []
  | .inr (i,l) => closePositive (labelKey l) (p (returned i)).1

def footprintValue (f : OrdinaryFootprint) (p : Assignment) (k : Nat) : Ty :=
  if k = receiverType f.call then nominal listKey [.inl (footprintItem p f.item)]
  else if k = itemType f.call then footprintItem p f.item
  else match f.recs.find? (fun ir => ir.1 == k/4) with
    | none => (p k).1
    | some (i,l) =>
      let ret := closePositive (labelKey l) (p (returned i)).1
      if k%4==0 then ret
      else if k%4==1 then CommonNominalFullCarrier.record (labelKey l) ret .emptyRecord
      else (p k).1

theorem compact_valuation_factors_through_ordinary_source_footprint
    (s : Scheme) (p : Assignment) (k : Nat) :
    instantiateValue s p k = footprintValue (footprint s) p k := by
  have itemEq : itemAt p s.item = footprintItem p (shapeItem s.item) := by
    cases s.item <;> rfl
  unfold instantiateValue footprintValue
  simp only [footprint,itemEq]
  by_cases h₁ : k = receiverType s.originalPrefix.callOwner
  · simp [h₁] <;> rfl
  · by_cases h₂ : k = itemType s.originalPrefix.callOwner
    · simp [h₂] <;> rfl
    · simp only [h₁,h₂,ite_false,List.find?_map]
      change (match s.recs.find? (fun ir => ir.1 == k/4) with
        | none => (p k).1
        | some (i,r) =>
          if k%4==0 then returnAt p i r
          else if k%4==1 then
            CommonNominalFullCarrier.record (labelKey r.field) (returnAt p i r) .emptyRecord
          else (p k).1) =
        (match (s.recs.find? (fun ir => ir.1 == k/4)).map shapeRow with
        | none => (p k).1
        | some (i,l) =>
          let ret := closePositive (labelKey l) (p (returned i)).1
          if k%4==0 then ret
          else if k%4==1 then CommonNominalFullCarrier.record (labelKey l) ret .emptyRecord
          else (p k).1)
      cases s.recs.find? (fun ir => ir.1 == k/4) <;> rfl

theorem equal_ordinary_footprints_preserve_the_entire_compact_assignment
    {s t : Scheme} (same : footprint s = footprint t) (param : Assignment) :
    instantiate s param = instantiate t param := by
  funext k
  unfold instantiate
  rw [compact_valuation_factors_through_ordinary_source_footprint,
    compact_valuation_factors_through_ordinary_source_footprint,same]

theorem lowered_footprint_reads_only_original_ordinal_field_and_item
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    (lowerOriginal b q).map footprint =
      (readItem f q c.operand).map (fun x => ⟨q,(recRoster f).map shapeRow,shapeItem x⟩) := by
  obtain ⟨p,read,exactP⟩ := S2.unchanged_scoped_s2_ordinary_source_lowering_holds b f q c auth call
  have dec := (original_file_decoder_iff_actual_written_file b f).mpr auth
  unfold lowerOriginal
  rw [dec]
  change ((do
    let .call cc ← atStmt f q | none
    let pp ← S2.lowerOriginal b q
    let x ← readItem f q cc.operand
    some (⟨pp,recRoster f,x⟩ : Scheme)) : Option Scheme).map footprint = _
  rw [call]
  change ((do
    let pp ← S2.lowerOriginal b q
    let x ← readItem f q c.operand
    some (⟨pp,recRoster f,x⟩ : Scheme)) : Option Scheme).map footprint = _
  rw [read]
  cases got : readItem f q c.operand with
  | none => rfl
  | some x =>
    change some (⟨p.callOwner,(recRoster f).map shapeRow,shapeItem x⟩ : OrdinaryFootprint) =
      some ⟨q,(recRoster f).map shapeRow,shapeItem x⟩
    rw [exactP.1]

theorem changing_real_named_expectation_does_not_change_ordinary_compiled_model
    (param : Assignment) :
    ∃ a b, solveOriginal checkRose.text.toByteArray 11 param = some a ∧
      solveOriginal wrongAzure.text.toByteArray 11 param = some b ∧ JointSame a b := by
  have sa := authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.1
  have sb := authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2
  have ca : CallAt checkRose 11 seedCall := rfl
  have cb : CallAt wrongAzure 11 seedCall := rfl
  obtain ⟨s,sRead,sExact⟩ := unchanged_scoped_S4_correlated_scheme_holds _ _ _ _ sa ca
  obtain ⟨t,tRead,tExact⟩ := unchanged_scoped_S4_correlated_scheme_holds _ _ _ _ sb cb
  have h₁ := lowered_footprint_reads_only_original_ordinal_field_and_item sa ca
  have h₂ := lowered_footprint_reads_only_original_ordinal_field_and_item sb cb
  rw [sRead] at h₁
  rw [tRead] at h₂
  have f₁ : some (footprint s) = some ⟨11,[(10,"next")],.inl 0⟩ := h₁
  have f₂ : some (footprint t) = some ⟨11,[(10,"next")],.inl 0⟩ := h₂
  have common : footprint s = footprint t := Option.some.inj (f₁.trans f₂.symm)
  have both := equal_ordinary_footprints_preserve_the_entire_compact_assignment common param
  obtain ⟨a,ranA,aSound,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model sExact param
  obtain ⟨b,ranB,bSound,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model tExact param
  rw [both] at aSound
  exact ⟨a,b,by simp [solveOriginal,sRead,ranA],
    by simp [solveOriginal,tRead,ranB], fun k =>
      ⟨eqv_trans (aSound k).1 (eqv_symm (bSound k).1),(aSound k).2.trans (bSound k).2.symm⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
