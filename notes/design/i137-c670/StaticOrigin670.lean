import OriginalSubmission670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669

/-- Source-position payload of the independent C651 audit, not the frozen
C651 Lean type. Ordinal is preserved in equality, not derived from a slice. -/
structure TokenOrigin where
  name : String
  file : String
  ordinal : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure UnexpectedName where
  roleName : TokenOrigin
  implementationName : TokenOrigin
  signatureName : TokenOrigin
  methodName : TokenOrigin
  deriving DecidableEq, Repr

def references (f : UnexpectedName) : List TokenOrigin :=
  [f.roleName,f.implementationName,f.signatureName,f.methodName]

def tokenBytes (t : TokenOrigin) : Bytes := t.name.toUTF8.data.toList

def tokenOriginCheck (files : List OriginalPayload) (t : TokenOrigin) : Bool :=
  (uniqueOriginal files t.file).any fun raw =>
    decide (t.lo < t.hi ∧ t.hi ≤ raw.length ∧ originalSlice raw ⟨t.lo,t.hi⟩ = tokenBytes t)

def TokenWritten (files : List OriginalPayload) (t : TokenOrigin) : Prop :=
  ∃ raw, OriginalUnique files t.file raw ∧ t.lo < t.hi ∧ t.hi ≤ raw.length ∧
    originalSlice raw ⟨t.lo,t.hi⟩ = tokenBytes t

theorem token_origin_exact (files : List OriginalPayload) (t : TokenOrigin) :
    tokenOriginCheck files t = true ↔ TokenWritten files t := by
  unfold tokenOriginCheck TokenWritten
  simp only [← unique_original_iff]
  cases h : uniqueOriginal files t.file with
  | none => simp [Option.any]
  | some raw => simp [Option.any]

def packetOriginsCheck (files : List OriginalPayload) (fs : List UnexpectedName) : Bool :=
  fs.all (fun f => (references f).all (tokenOriginCheck files))

theorem packet_origins_exact (files : List OriginalPayload) (fs : List UnexpectedName) :
    packetOriginsCheck files fs = true ↔ ∀ f ∈ fs, ∀ t ∈ references f, TokenWritten files t := by
  simp [packetOriginsCheck,List.all_eq_true,token_origin_exact]

def verifyOldOrigins (old : StaticEngine Success UnexpectedName) : StaticEngine Success UnexpectedName :=
  fun files q =>
    match old files q with
    | some (.diagnostic fs) => if packetOriginsCheck files fs then some (.diagnostic fs) else none
    | x => x

theorem origin_checked_old_diagnostic_exact (old : StaticEngine Success UnexpectedName)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List UnexpectedName) :
    verifyOldOrigins old files q = some (.diagnostic fs) ↔
      old files q = some (.diagnostic fs) ∧ ∀ f ∈ fs, ∀ t ∈ references f, TokenWritten files t := by
  rw [← packet_origins_exact]
  cases e : old files q with
  | none => simp [verifyOldOrigins,e]
  | some x =>
    cases x with
    | resolved x => simp [verifyOldOrigins,e]
    | diagnostic gs =>
      cases h : packetOriginsCheck files gs with
      | false =>
        simp [verifyOldOrigins,e,h]
        intro same
        cases same
        simp [h]
      | true =>
        simp [verifyOldOrigins,e,h]
        intro same
        cases same
        exact h

theorem origin_check_does_not_change_resolved (old : StaticEngine Success UnexpectedName)
    (files : List OriginalPayload) (q : OccurrenceQuery) (x : Success) :
    verifyOldOrigins old files q = some (.resolved x) ↔ old files q = some (.resolved x) := by
  cases e : old files q with
  | none => simp [verifyOldOrigins,e]
  | some x =>
    cases x with
    | resolved a => simp [verifyOldOrigins,e]
    | diagnostic gs => by_cases good : packetOriginsCheck files gs = true <;> simp [verifyOldOrigins,e,good]

theorem checked_diagnostic_has_old_exact_origins_and_new_occurrence [DecidableEq Success]
    (port : FrontEnd Product) (old : StaticEngine Success UnexpectedName)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List UnexpectedName) :
    checkOriginal port (verifyOldOrigins old) files q (.diagnostic fs) = true ↔
      old files q = some (.diagnostic fs) ∧
      (∀ f ∈ fs, ∀ t ∈ references f, TokenWritten files t) ∧
      fs ≠ [] ∧ ∃ out, OriginalAdmitted port files q out := by
  rw [(both_original_endpoints_exact _ _ _ _ _).2,WrittenOutcome,
    origin_checked_old_diagnostic_exact]
  simp only [and_assoc]

#print axioms token_origin_exact
#print axioms packet_origins_exact
#print axioms origin_checked_old_diagnostic_exact
#print axioms origin_check_does_not_change_resolved
#print axioms checked_diagnostic_has_old_exact_origins_and_new_occurrence
end Dots.I137.C670
