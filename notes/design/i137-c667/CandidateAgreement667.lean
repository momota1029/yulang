import CandidateWindows667
import OriginalWindowGuard666

namespace Dots.I137.C667.Mask
open Dots.I137.C666

def physical (s : OwnerShape.Span) : Range := ⟨s.lo,s.hi⟩

def view (s : OwnerShape.Triple) : Three :=
  ⟨physical s.receiver,physical s.field,physical s.argument⟩

theorem view_injective : Function.Injective view := by
  intro a b h
  cases a with
  | mk r f t =>
    cases b with
    | mk r' f' t' =>
      cases r; cases f; cases t; cases r'; cases f'; cases t'
      simpa [view,physical] using h

/-- Fixture oracle and supplied CST observation must agree about the same
original-byte window. The CST must come from a real same-parse source in
order for this checker to mean an implementation conformance result. -/
def checkAgreement (path : String) (raw : List UInt8) (window : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation) :
    Option Three :=
  if TerminalWindow.window raw = some (window.lo,window.hi) then do
    let candidate ← guardedAt raw window opener mark zones
    let observed ← OriginalWindowGuard.inspectOriginal path raw s
    if candidate = view observed then some candidate else none
  else none

def Agreement (path : String) (raw : List UInt8) (window : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation)
    (t : Three) : Prop :=
  TerminalWindow.window raw = some (window.lo,window.hi) ∧
  guardedAt raw window opener mark zones = some t ∧
  ∃ observed, OriginalWindowGuard.OriginalWritten path raw s observed ∧ t = view observed

theorem check_agreement_exact (path : String) (raw : List UInt8) (window : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation) (t : Three) :
    checkAgreement path raw window opener mark zones s = some t ↔
      Agreement path raw window opener mark zones s t := by
  constructor
  · intro h
    unfold checkAgreement at h
    split at h
    · rename_i w
      cases e : guardedAt raw window opener mark zones with
      | none => simp [e] at h
      | some x =>
        have shape := OriginalWindowGuard.inspect_original_exact path raw s
        cases v : OriginalWindowGuard.inspectOriginal path raw s with
        | none => simp [e,v] at h
        | some observed =>
          by_cases equal : x = view observed
          · have et : x = t := by simpa [e,v,equal] using h
            exact ⟨w,et ▸ e,observed,(shape _).mp v,et ▸ equal⟩
          · simp [e,v,equal] at h
    · contradiction
  · rintro ⟨w,e,observed,v,eq⟩
    suffices p : OriginalWindowGuard.inspectOriginal path raw s = some observed by
      simp [checkAgreement,w,e,p,eq]
    exact (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr v

theorem agreement_needs_known_recovery (path : String) (raw : List UInt8) (window : Range)
    (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation) (t : Three)
    (h : checkAgreement path raw window opener mark zones s = some t) :
    s.recovery.isSome = true := by
  obtain ⟨_,_,p,a,_⟩ := (check_agreement_exact _ _ _ _ _ _ _ _).mp h
  rcases a with ⟨_,_,pre,body,_,wit⟩
  rcases wit with ⟨_,_,_,_,_,_,_,recs,known,_⟩
  simp [known]

theorem agreement_does_not_attest_outside_raw_shape (path : String) (raw : List UInt8)
    (w : Range) (opener mark : Nat) (zones : List Range) (s : OriginalWindowGuard.Observation)
    (h : guardedAt raw w opener mark zones = none) :
    checkAgreement path raw w opener mark zones s = none := by
  by_cases e : TerminalWindow.window raw = some (w.lo,w.hi) <;> simp [checkAgreement,e,h]

#print axioms view_injective
#print axioms check_agreement_exact
#print axioms agreement_needs_known_recovery
#print axioms agreement_does_not_attest_outside_raw_shape

end Dots.I137.C667.Mask
