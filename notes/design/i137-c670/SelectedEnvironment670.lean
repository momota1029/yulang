import FrozenBridge670
import NodeOnly670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C669 Dots.I137.C667.Mask

/-- Trusted adapter hooks, not argument fields supplied by a submission.
Environment is an abstract selected-environment key; comparison alone is
not authentication of a serialized key or evidence of Rust identity. -/
structure EnvParsePort (Environment Product : Type) where
  selectFromOriginal : List OriginalPayload → String → Bytes → Option Environment
  parseIn : Environment → List OriginalPayload → String → Bytes → Option Product
  reported : Product → Environment

def parseInSelected [DecidableEq Environment] (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (path : String) (raw : Bytes) : Option Product := do
  let env ← a.selectFromOriginal files path raw
  let found ← a.parseIn env files path raw
  if a.reported found = env then some found else none

def useSelectedEnvironment [DecidableEq Environment]
    (f : FrontEnd Product) (a : EnvParsePort Environment Product) : FrontEnd Product :=
  {f with parse := parseInSelected a}

def InSelectedEnvironment (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (path : String) (raw : Bytes) (p : Product) : Prop :=
  ∃ env, a.selectFromOriginal files path raw = some env ∧
    a.parseIn env files path raw = some p ∧ a.reported p = env

theorem selected_parse_exact [DecidableEq Environment]
    (a : EnvParsePort Environment Product) (files : List OriginalPayload) (path : String)
    (raw : Bytes) (p : Product) :
    parseInSelected a files path raw = some p ↔ InSelectedEnvironment a files path raw p := by
  constructor
  · intro h
    unfold parseInSelected at h
    obtain ⟨env,e,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨prod,stored,eq⟩ := Option.bind_eq_some_iff.mp r
    split at eq
    · rename_i same
      cases eq
      exact ⟨env,e,stored,same⟩
    · contradiction
  · rintro ⟨env,a₁,a₂,key⟩
    simp [parseInSelected,a₁,a₂,key]

theorem cannot_authenticate_stale_environment_with_identical_original_path_and_bytes
    [DecidableEq Environment] (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (path : String) (raw : Bytes)
    (e : Environment) (p : Product)
    (selection : a.selectFromOriginal files path raw = some e)
    (proposal : a.parseIn e files path raw = some p)
    (stale : a.reported p ≠ e) :
    parseInSelected a files path raw = none := by
  simp [parseInSelected,selection,proposal,stale]

theorem projected_admission_requires_the_selected_environment [DecidableEq Environment]
    (f : FrontEnd Product) (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : Admitted) :
    OriginalAdmitted (withArchivedSites (useSelectedEnvironment f a) q) files q out ↔
      ∃ p raw product, frozenPack files q = some p ∧ out.site = asSite p.call ∧
        OriginalUnique files q.file raw ∧ InSelectedEnvironment a files q.file raw product ∧
        ProductWritten f product q.file raw out.site out := by
  rw [projected_admission_exact]
  simp only [useSelectedEnvironment,selected_parse_exact]
  rfl

theorem no_environment_unavailable_fallback_from_raw_syntax [DecidableEq Environment]
    (f : FrontEnd Product) (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (q : OccurrenceQuery) (raw : Bytes)
    (unique : OriginalUnique files q.file raw)
    (unknown : a.selectFromOriginal files q.file raw = none) :
    admitOriginal (useSelectedEnvironment f a) files q = none := by
  unfold admitOriginal
  rw [(unique_original_iff _ _ _).mpr unique]
  cases h : sourceSite ((useSelectedEnvironment f a).pack files) q <;>
    simp [useSelectedEnvironment,parseInSelected,unknown]

theorem accepted_frozen_packet_lifts_from_one_selected_product [DecidableEq Environment]
    (f : FrontEnd Product) (a : EnvParsePort Environment Product)
    (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs : List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :
    checkProjected (useSelectedEnvironment f a) files q (.diagnostic fs) = true ↔
      frozenFaults files q = some fs ∧ fs ≠ [] ∧
      ∃ p raw product out, frozenPack files q = some p ∧ out.site = asSite p.call ∧
        OriginalUnique files q.file raw ∧ InSelectedEnvironment a files q.file raw product ∧
        ProductWritten f product q.file raw out.site out := by
  rw [projected_check_matches_repaired_execution,repaired_projected_diagnostic_exact]
  simp only [useSelectedEnvironment,selected_parse_exact]
  rfl

#print axioms selected_parse_exact
#print axioms cannot_authenticate_stale_environment_with_identical_original_path_and_bytes
#print axioms projected_admission_requires_the_selected_environment
#print axioms no_environment_unavailable_fallback_from_raw_syntax
#print axioms accepted_frozen_packet_lifts_from_one_selected_product
end Dots.I137.C670
