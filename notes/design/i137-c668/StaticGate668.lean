import OccurrenceBridge668

namespace Dots.I137.C668
open Dots.I137.C666

/-- Interface model of the old pilot's two output routes; it does not
import or change the frozen C650/C651 result definitions. -/
inductive Reply (Successful Fault : Type) where
  | resolved (result : Successful)
  | diagnostic (faults : List Fault)
  deriving DecidableEq, Repr

def gateReply (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation) :
    Option (Reply Successful Fault) → Option (Reply Successful Fault)
  | none => none
  | some (.resolved a) => some (.resolved a)
  | some (.diagnostic fs) =>
    if fs.isEmpty then none
    else if (bindOccurrence sites q raw snap).isSome then some (.diagnostic fs)
    else none

def GateWritten (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) : Reply Successful Fault → Prop
  | .resolved a => old = some (.resolved a)
  | .diagnostic fs =>
    old = some (.diagnostic fs) ∧ fs ≠ [] ∧ ∃ b, BoundWritten sites q raw snap b

theorem gate_reply_exact (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (reply : Reply Successful Fault) :
    gateReply sites q raw snap old = some reply ↔ GateWritten sites q raw snap old reply := by
  cases old with
  | none => cases reply <;> simp [gateReply,GateWritten]
  | some old =>
    cases old with
    | resolved a => cases reply <;> simp [gateReply,GateWritten]
    | diagnostic fs =>
      cases fs with
      | nil =>
        cases reply <;> simp [gateReply,GateWritten,eq_comm]
        exact fun e n => False.elim (n e)
      | cons f fs =>
        have good : (bindOccurrence sites q raw snap).isSome = true ↔
            ∃ b, BoundWritten sites q raw snap b := by
          simp only [← binding_iff]
          cases bindOccurrence sites q raw snap <;> simp
        cases reply with
        | resolved x =>
          by_cases b : (bindOccurrence sites q raw snap).isSome = true <;> simp [gateReply,GateWritten,b]
        | diagnostic l =>
          by_cases b : (bindOccurrence sites q raw snap).isSome = true
          · have g := good.mp b
            simp [gateReply,GateWritten,b,g,eq_comm]
            intro eq
            subst l
            simp
          · have n : ¬∃ y, BoundWritten sites q raw snap y := fun g => b (good.mpr g)
            simp [gateReply,GateWritten,b,n]

theorem never_changes_normal_route (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (a : Successful) :
    gateReply sites q raw snap old = some (.resolved a) ↔ old = some (.resolved a) :=
  gate_reply_exact sites q raw snap old _

theorem diagnostic_preserves_old_packet_and_owned_query (sites : List LexicalSite)
    (q : OccurrenceQuery) (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (fs : List Fault)
    (h : gateReply sites q raw snap old = some (.diagnostic fs)) :
    old = some (.diagnostic fs) ∧ fs ≠ [] ∧
    ∃ b : BoundOccurrence, b.lexicalSite.ordinal = q.ordinal ∧
      I137Observer662.RecoveryFree snap.recovery
        (HeldRoot.observeSpan ⟨b.plan.window.lo,b.plan.window.hi⟩) b.directRootOrdinal := by
  obtain ⟨prior,nonempty,b,rel⟩ := (gate_reply_exact _ _ _ _ _ _).mp h
  exact ⟨prior,nonempty,b,binding_has_selected_root_safety _ _ _ _ _ ((binding_iff _ _ _ _ _).mpr rel)⟩

/-- The reply layer has no extra candidate, selection or wiring premise
on the diagnostic route. An old static fault and verified same-query
occurrence are enough inside this interface model. -/
theorem static_route_does_not_require_success (sites : List LexicalSite)
    (q : OccurrenceQuery) (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (fs : List Fault) (nonempty : fs ≠ []) (b : BoundOccurrence)
    (occurrence : BoundWritten sites q raw snap b) :
    gateReply (Successful := Successful) sites q raw snap (some (.diagnostic fs)) =
      some (.diagnostic fs) :=
  (gate_reply_exact _ _ _ _ _ _).mpr ⟨rfl,nonempty,b,occurrence⟩

theorem absent_gate_cannot_create_diagnostics (sites : List LexicalSite)
    (q : OccurrenceQuery) (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (fs : List Fault)
    (missing : bindOccurrence sites q raw snap = none) :
    gateReply sites q raw snap old ≠ some (.diagnostic fs) := by
  intro h
  obtain ⟨_,_,b,rel⟩ := (gate_reply_exact _ _ _ _ _ _).mp h
  have x := (binding_iff _ _ _ _ _).mpr rel
  rw [missing] at x
  contradiction

#print axioms gate_reply_exact
#print axioms never_changes_normal_route
#print axioms diagnostic_preserves_old_packet_and_owned_query
#print axioms static_route_does_not_require_success
#print axioms absent_gate_cannot_create_diagnostics

end Dots.I137.C668
