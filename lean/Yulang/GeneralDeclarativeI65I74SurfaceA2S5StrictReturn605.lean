import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadReceipt605
import Yulang.GeneralDeclarativeI65I74I107DeclaredK2Boundary550

/-! Put the actual source-derived field edge into the existing
strict declared-quotient relation. This is a local relation witness
for the prepared model, not the final language classifier. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open Yulang.I107FixedGoals550
open CommonRecursiveNominalIntervals (Endpoint)
open CommonDeclaredNominalInspection (Registry)
open CommonNominalFullCarrier (Subtype subtype_refl)

def ordinaryPort (port : Nat) : Endpoint Nat := .ordinary (.var port)

/-- The additional structural relation is not arbitrary input to the
proof: an edge records the exact recomputed original-call field step. -/
def OriginalFieldEdge (b : ByteArray) (q : Nat) (u v : Endpoint Nat) : Prop :=
  ∃ s, followOriginal b q = some (some s) ∧
    u = ordinaryPort s.sourcePort ∧ v = ordinaryPort s.targetPort

/-- A physical step and both independent declared comparison
directions give a strict return at that actual observed port. The
comparison is about the same solved assignment at the two ports. -/
theorem exact_original_field_step_has_one_declared_structural_return
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {step : Step}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (ran : followOriginal b q = some (some step)) (registry : Registry) :
    ∃ p seats, rosterOriginal b q = some (p,seats) ∧
      ExactOriginalRoster b f q c p seats ∧
      DeclaredStrictReturn registry p.leastModel (OriginalFieldEdge b q)
        (ordinaryPort step.sourcePort) := by
  have receipt := authored_original_continuation_supplies_its_verified_endpoint_receipt
    auth call ran
  obtain ⟨p,seats,_,_,roster,_,exactRoster,_,_,_,_,inSameModel⟩ := receipt.jointly
  have comparison : DeclaredSame registry p.leastModel
      (ordinaryPort step.targetPort) (ordinaryPort step.sourcePort) := by
    constructor
    · apply GeneralDeclarativeWitnessFullIntervals357.ContextDerives.ordinary
      change Subtype (p.leastModel step.targetPort).1 (p.leastModel step.sourcePort).1
      rw [inSameModel]
      exact subtype_refl _
    · apply GeneralDeclarativeWitnessFullIntervals357.ContextDerives.ordinary
      change Subtype (p.leastModel step.sourcePort).1 (p.leastModel step.targetPort).1
      rw [inSameModel]
      exact subtype_refl _
  exact ⟨p,seats,roster,exactRoster,.structural
    (.inr ⟨step,ran,rfl,rfl⟩) (.equiv comparison (.nil _))⟩


/-- Structural field steps are physically nonreflexive. Any
self-return above owes its last hop to declared equality, not to an
identity edge of the original field relation. -/
theorem original_field_edge_is_never_an_identity_cache_edge
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c) (v : Endpoint Nat) :
    ¬ OriginalFieldEdge b q v v := by
  rintro ⟨s,ran,a,z⟩
  have evidence := authored_original_continuation_supplies_its_verified_endpoint_receipt
    auth call ran
  obtain ⟨_,_,_,_,_,_,_,_,_,_,different,_⟩ := evidence.jointly
  exact different (Core.PresenceGeneration.TyTerm.var.inj (Endpoint.ordinary.inj (a.symm.trans z)))

/-- Capturing the recursion without a field read cannot supply an
extra original structural edge in this relation. -/
theorem no_structural_edge_from_an_actual_no_traversal
    {b : ByteArray} {q : Nat} (skip : followOriginal b q = some none)
    (u v : Endpoint Nat) :
    ¬ OriginalFieldEdge b q u v := by
  rintro ⟨s,seen,_,_⟩
  rw [skip] at seen
  simp at seen


private theorem empty_original_edge_cannot_start_a_strict_ordinary_walk
    {registry : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (nilExtra : ∀ a z, ¬ extra a z) {strict : Bool} {a z : Endpoint Nat}
    (path : DeclaredQuotientPath registry m extra strict a z) :
    (∃ t, a = .ordinary t) → strict = false := by
  induction path with
  | nil => intro _; rfl
  | equiv comp _ ih =>
    rintro ⟨t,rfl⟩
    have forward := comp.1
    cases forward with
    | ordinary _ => exact ih ⟨_,rfl⟩
  | structural edge _ _ =>
    rintro ⟨t,rfl⟩
    rcases edge with native | extraEdge
    · cases native
    · exact False.elim (nilExtra _ _ extraEdge)

/-- A computed no-traversal has no strict return in this local
relation, even when distinct ordinary source ports are type-equal. -/
theorem no_traversal_has_no_strict_ordinary_return_in_the_local_relation
    {b : ByteArray} {q : Nat} (skip : followOriginal b q = some none)
    (registry : Registry) (m : Assignment550) (port : Nat) :
    ¬ DeclaredStrictReturn registry m (OriginalFieldEdge b q) (ordinaryPort port) := by
  intro ret
  have notStrict := empty_original_edge_cannot_start_a_strict_ordinary_walk
    (no_structural_edge_from_an_actual_no_traversal skip) ret ⟨_,rfl⟩
  cases notStrict

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
