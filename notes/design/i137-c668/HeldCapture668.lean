import BundleGate668

namespace Dots.I137.C668
open Dots.I137.C666

/-- Abstract names for retained parse products, not serializable Rust
pointers. Public metadata is not proof of identity. This interface checks
values from the acquisition boundary but cannot authenticate copied tags. -/
structure HeldParse where
  brand : Nat
  revision : Nat
  syntaxFingerprint : Nat
  sourceFile : String
  source : List UInt8
  deriving DecidableEq, Repr

structure RootCapture where
  captureBrand : Nat
  entries : List HeldRoot.Entry

structure RecoveryCapture where
  captureBrand : Nat
  projected : Option (List I137Observer662.Recovery)

def acquire (held : HeldParse) (nodes : RootCapture) (recover : RecoveryCapture) :
    Option OriginalWindowGuard.Observation := do
  if nodes.captureBrand = held.brand ∧ recover.captureBrand = held.brand then
    let good ← recover.projected
    return ⟨held.sourceFile,held.source,nodes.entries,some good⟩
  else none

def CaptureWritten (held : HeldParse) (nodes : RootCapture) (recover : RecoveryCapture)
    (out : OriginalWindowGuard.Observation) : Prop :=
  nodes.captureBrand = held.brand ∧ recover.captureBrand = held.brand ∧
  ∃ facts, recover.projected = some facts ∧
     out = ⟨held.sourceFile,held.source,nodes.entries,some facts⟩

theorem acquire_exact (held : HeldParse) (nodes : RootCapture) (recover : RecoveryCapture)
    (out : OriginalWindowGuard.Observation) :
    acquire held nodes recover = some out ↔ CaptureWritten held nodes recover out := by
  constructor
  · intro h
    unfold acquire at h
    split at h
    · rename_i ids
      cases e : recover.projected with
      | none => simp [e] at h
      | some facts =>
        have same : (⟨held.sourceFile,held.source,nodes.entries,some facts⟩ :
            OriginalWindowGuard.Observation) = out := by simpa [e] using h
        exact ⟨ids.1,ids.2,facts,e,same.symm⟩
    · contradiction
  · rintro ⟨node,recovery,facts,e,rfl⟩
    simp [acquire,node,recovery,e]

def replayHeld (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (held : HeldParse) (nodes : RootCapture) (recover : RecoveryCapture)
    (old : Option (Reply Successful Fault)) : Option (Reply Successful Fault) :=
  match old with
  | some (.resolved a) => some (.resolved a)
  | none => none
  | some (.diagnostic fs) => do
      let s ← acquire held nodes recover
      gateBundle files sites q s (some (.diagnostic fs))

theorem diagnosis_from_one_held_parse (files : List OriginalPayload)
    (sites : List LexicalSite) (q : OccurrenceQuery) (held : HeldParse)
    (nodes : RootCapture) (recover : RecoveryCapture) (old : Option (Reply Successful Fault))
    (fs : List Fault) :
    replayHeld files sites q held nodes recover old = some (.diagnostic fs) ↔
      old = some (.diagnostic fs) ∧ fs ≠ [] ∧
      ∃ s b, CaptureWritten held nodes recover s ∧ BundleWritten files sites q s b := by
  cases old with
  | none => simp [replayHeld]
  | some prior =>
    cases prior with
    | resolved a => simp [replayHeld]
    | diagnostic before =>
      change (acquire held nodes recover).bind
        (fun s => gateBundle (Successful := Successful) files sites q s (some (.diagnostic before))) =
          some (.diagnostic fs) ↔ _
      simp only [Option.bind_eq_some_iff,bundle_diagnostic_exact,acquire_exact,
        Option.some.injEq,Reply.diagnostic.injEq]
      constructor
      · rintro ⟨s,heldHere,rfl,nonempty,b,source⟩
        exact ⟨rfl,nonempty,s,b,heldHere,source⟩
      · rintro ⟨rfl,nonempty,s,b,heldHere,source⟩
        exact ⟨s,heldHere,rfl,nonempty,b,source⟩

def samePublicMetadata (a b : HeldParse) : Prop :=
  a.revision = b.revision ∧ a.syntaxFingerprint = b.syntaxFingerprint ∧
  a.sourceFile = b.sourceFile ∧ a.source = b.source

theorem distinct_parses_can_agree_in_all_public_fields (a : HeldParse) :
    ∃ b, samePublicMetadata a b ∧ a.brand ≠ b.brand := by
  exact ⟨{ a with brand := a.brand+1 },⟨rfl,rfl,rfl,rfl⟩,by simp⟩

theorem from_foreign_brand_rejected_even_if_public_fields_same (a b : HeldParse)
    (nodes : RootCapture) (recover : RecoveryCapture) (_metadata : samePublicMetadata a b)
    (foreign : a.brand ≠ b.brand) (actual : recover.captureBrand = b.brand) :
    acquire a nodes recover = none := by
  have mismatch : recover.captureBrand ≠ a.brand := by rw [actual]; exact Ne.symm foreign
  simp [acquire,mismatch]

theorem same_brand_without_projection_is_still_unknown
    (held : HeldParse) (nodes : RootCapture) (recover : RecoveryCapture)
    (unknown : recover.projected = none) :
    acquire held nodes recover = none := by
  unfold acquire
  split <;> simp [unknown]

theorem normal_reply_does_not_require_capture (files : List OriginalPayload)
    (sites : List LexicalSite) (q : OccurrenceQuery) (held : HeldParse)
    (nodes : RootCapture) (recover : RecoveryCapture) (out : Successful) :
    replayHeld (Fault := Fault) files sites q held nodes recover (some (.resolved out)) =
      some (.resolved out) := rfl

#print axioms acquire_exact
#print axioms diagnosis_from_one_held_parse
#print axioms distinct_parses_can_agree_in_all_public_fields
#print axioms from_foreign_brand_rejected_even_if_public_fields_same
#print axioms same_brand_without_projection_is_still_unknown
#print axioms normal_reply_does_not_require_capture

end Dots.I137.C668
