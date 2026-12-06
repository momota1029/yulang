import OneProduct670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669

abbrev StaticEngine (Success Fault : Type) :=
  List OriginalPayload → OccurrenceQuery → Option (Reply Success Fault)

def runOriginal (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Option (Reply Success Fault) :=
  match old files q with
  | none => none
  | some (.resolved a) => some (.resolved a)
  | some (.diagnostic fs) =>
    if fs.isEmpty then none else (admitOriginal port files q).map (fun _ => .diagnostic fs)

def checkOriginal [DecidableEq Success] [DecidableEq Fault] (port : FrontEnd Product)
    (old : StaticEngine Success Fault) (files : List OriginalPayload)
    (q : OccurrenceQuery) (result : Reply Success Fault) : Bool :=
  decide (runOriginal port old files q = some result)

/-- The witnessed original syntax is independent of the reported static
payload. There is no parameter for a submitted tree, supplied pack or
resolution witness. The port and old engine remain fixed implementation
parameters, for which the native conformance proof is separate. -/
def WrittenOutcome (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Reply Success Fault → Prop
  | .resolved x => old files q = some (.resolved x)
  | .diagnostic fs => old files q = some (.diagnostic fs) ∧ fs ≠ [] ∧
      ∃ out, OriginalAdmitted port files q out

theorem run_diagnostic_exact (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Fault) :
    runOriginal port old files q = some (.diagnostic fs) ↔
      WrittenOutcome port old files q (.diagnostic fs) := by
  cases h : old files q with
  | none => simp [runOriginal,WrittenOutcome,h]
  | some result =>
    cases result with
    | resolved x => simp [runOriginal,WrittenOutcome,h]
    | diagnostic prior =>
      cases prior with
      | nil =>
        simp [runOriginal,WrittenOutcome,h]
        exact fun same ne => False.elim (ne same)
      | cons first rest =>
        cases p : admitOriginal port files q with
        | none => simp [runOriginal,WrittenOutcome,h,p,← admit_original_exact]
        | some found =>
          have e := (admit_original_exact _ _ _ _).mp p
          simp [runOriginal,WrittenOutcome,h,p,show ∃ out, OriginalAdmitted port files q out from ⟨found,e⟩]
          exact fun same => same ▸ List.cons_ne_nil first rest

theorem previously_resolved_exact (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (x : Success) :
    runOriginal port old files q = some (.resolved x) ↔ old files q = some (.resolved x) := by
  cases a : old files q with
  | none => simp [runOriginal,a]
  | some y =>
    cases y with
    | resolved z => simp [runOriginal,a]
    | diagnostic fs => cases admitOriginal port files q <;> simp [runOriginal,a]

theorem both_original_endpoints_exact [DecidableEq Success] [DecidableEq Fault]
    (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : Reply Success Fault) :
    (runOriginal port old files q = some out ↔ WrittenOutcome port old files q out) ∧
    (checkOriginal port old files q out = true ↔ WrittenOutcome port old files q out) := by
  have h : runOriginal port old files q = some out ↔ WrittenOutcome port old files q out := by
    cases out
    · exact previously_resolved_exact _ _ _ _ _
    · exact run_diagnostic_exact _ _ _ _ _
  exact ⟨h,by simpa [checkOriginal] using h⟩

theorem accepted_diagnostic_packet_is_original_exact [DecidableEq Success] [DecidableEq Fault]
    (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs gs : List Fault)
    (allowed : checkOriginal port old files q (.diagnostic fs) = true) :
    checkOriginal port old files q (.diagnostic gs) = true ↔ gs = fs := by
  constructor
  · intro h
    have p := of_decide_eq_true allowed
    have r := of_decide_eq_true h
    exact Reply.diagnostic.inj (Option.some.inj (r.symm.trans p))
  · rintro rfl
    exact allowed

theorem model_diagnostic_still_depends_only_on_witness_not_candidate_availability
    [DecidableEq Success] [DecidableEq Fault]
    (port : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Fault)
    (h : admitOriginal port files q = none) :
    checkOriginal port old files q (.diagnostic fs) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have e := (both_original_endpoints_exact _ _ _ _ _).2.mp accepted
  obtain ⟨_,_,out,w⟩ := e
  have impossible := (admit_original_exact _ _ _ _).mpr w
  simp [h] at impossible

#print axioms run_diagnostic_exact
#print axioms previously_resolved_exact
#print axioms both_original_endpoints_exact
#print axioms accepted_diagnostic_packet_is_original_exact
#print axioms model_diagnostic_still_depends_only_on_witness_not_candidate_availability
end Dots.I137.C670
