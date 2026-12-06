import CoordinateFit670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C669 Dots.I137.C667.Mask

/-- What the selected raw bytes and existing lexical pack say, without
claiming a Rust tree or using a diagnostic, a candidate or a winner.
The lexical pack still uses its archived reader; this is not the final
language-wide written occurrence proposition. -/
def RawScopedSpelling (files : List OriginalPayload) (q : OccurrenceQuery) : Prop :=
  ∃ p raw spell, frozenPack files q = some p ∧ OriginalUnique files q.file raw ∧
    (asSite p.call).window = spell.physical.window ∧ FullWritten raw spell

def HeldHostMatch (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) : Prop :=
  ∃ p raw handle spell, frozenPack files q = some p ∧ OriginalUnique files q.file raw ∧
    port.parse files q.file raw = some handle ∧
    ProductWritten port handle q.file raw (asSite p.call) spell

theorem host_match_iff_exact_admission (port : FrontEnd Product)
    (files : List OriginalPayload) (q : OccurrenceQuery) :
    HeldHostMatch port files q ↔ ∃ out, admitOriginal (withArchivedSites port q) files q = some out := by
  constructor
  · rintro ⟨p,raw,handle,spell,pack,orig,read,auth⟩
    have eq := auth.1
    refine ⟨spell,(admit_original_exact _ _ _ _).mpr ((projected_admission_exact _ _ _ _).mpr
      ⟨p,raw,handle,pack,eq,orig,read,?_⟩)⟩
    rwa [eq]
  · rintro ⟨out,admitted⟩
    obtain ⟨p,raw,handle,pack,eq,orig,read,auth⟩ :=
      (projected_admission_exact _ _ _ _).mp ((admit_original_exact _ _ _ _).mp admitted)
    exact ⟨p,raw,handle,out,pack,orig,read,eq ▸ auth⟩

theorem host_witness_implies_pure_original_spelling (port : FrontEnd Product)
    (files : List OriginalPayload) (q : OccurrenceQuery) (h : HeldHostMatch port files q) :
    RawScopedSpelling files q := by
  obtain ⟨p,raw,handle,word,pack,orig,_,_,same,_,written,_⟩ := h
  exact ⟨p,raw,word.spelling,pack,orig,same,written⟩

/-- The external obligation is one direction only: given the independent
raw spelling and exact loaded request, actually acquire a compatible
native product. The reverse spelling implication is proved above. -/
def NativeCompletenessObligation (port : FrontEnd Product) : Prop :=
  ∀ files q, RawScopedSpelling files q → HeldHostMatch port files q

theorem equivalence_reduces_to_the_single_native_completeness_direction
    (port : FrontEnd Product) :
    NativeCompletenessObligation port ↔
      ∀ files q, RawScopedSpelling files q ↔
        ∃ out, admitOriginal (withArchivedSites port q) files q = some out := by
  constructor
  · intro good files q
    rw [← host_match_iff_exact_admission]
    exact ⟨good files q,host_witness_implies_pure_original_spelling _ _ _⟩
  · intro both files q raw
    exact (host_match_iff_exact_admission _ _ _).mpr ((both files q).mp raw)

theorem no_diagnostic_can_skip_the_raw_written_side
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (faults : List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault)
    (result : checkProjected port files q (.diagnostic faults) = true) :
    RawScopedSpelling files q := by
  have h := (repaired_projected_diagnostic_exact _ _ _ _).mp
    ((projected_check_matches_repaired_execution _ _ _ _).mp result)
  obtain ⟨_,_,p,raw,handle,out,pack,eq,orig,parse,details⟩ := h
  exact host_witness_implies_pure_original_spelling _ _ _
    ⟨p,raw,handle,out,pack,orig,parse,eq ▸ details⟩

def readRawScoped (files : List OriginalPayload) (q : OccurrenceQuery) : Option FullCall := do
  let p ← frozenPack files q
  let raw ← uniqueOriginal files q.file
  let c ← fullCall raw
  if (asSite p.call).window = c.physical.window then some c else none

theorem raw_scoped_reader_exact (files : List OriginalPayload) (q : OccurrenceQuery) :
    (readRawScoped files q).isSome = true ↔ RawScopedSpelling files q := by
  constructor
  · intro ok
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp ok
    unfold readRawScoped at h
    obtain ⟨p,packed,a⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨raw,orig,c⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨text,parsed,e⟩ := Option.bind_eq_some_iff.mp c
    split at e
    · rename_i equal
      exact ⟨p,raw,text,packed,(unique_original_iff _ _ _).mp orig,equal,(full_call_exact _ _).mp parsed⟩
    · contradiction
  · rintro ⟨p,raw,text,packed,orig,equal,grammar⟩
    apply Option.isSome_iff_exists.mpr
    refine ⟨text,?_⟩
    simp [readRawScoped,packed,(unique_original_iff _ _ _).mpr orig,(full_call_exact _ _).mpr grammar,equal]

theorem absent_native_product_is_not_a_raw_source_failure
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (raw : Bytes) (present : OriginalUnique files q.file raw)
    (absent : port.parse files q.file raw = none) :
    ¬ HeldHostMatch port files q := by
  rintro ⟨_,original,product,_,_,unique,parsed,_⟩
  have a := (unique_original_iff _ _ _).mpr present
  have b := (unique_original_iff _ _ _).mpr unique
  have e := Option.some.inj (b.symm.trans a)
  simp [e,absent] at parsed

#print axioms host_match_iff_exact_admission
#print axioms host_witness_implies_pure_original_spelling
#print axioms equivalence_reduces_to_the_single_native_completeness_direction
#print axioms no_diagnostic_can_skip_the_raw_written_side
#print axioms raw_scoped_reader_exact
#print axioms absent_native_product_is_not_a_raw_source_failure
end Dots.I137.C670
