import Yulang.I143HandlerRowBudget685

namespace Yulang.I143.C685.HandlerPoleBarrier
open Common (Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E)
open C681.Rectangles (T branches probe_exact)
open C681.ArgumentProjection (branchMeet meet_at)

/-- Exact contextual equivalence to one arrow forces a genuine argument
branch equivalent to its domain. Different branches cannot collectively
simulate the domain while each is strictly more restrictive. -/
theorem recover_branch (Q A B : T) (ri ro : Row) (r : Nat)
    (left : ProducerLeAt rowLe (r+1) Q (.arrow A ri B ro))
    (right : ProducerLeAt rowLe (r+1) (.arrow A ri B ro) Q) :
    ∃ C ∈ branches Q, ProducerLeAt rowLe r A (branchMeet C) ∧
      ProducerLeAt rowLe r (branchMeet C) A := by
  let e : E := ⟨fun _ => A,fun _ => []⟩
  have accepts : ProbeAt rowLe (r+1) e (.arrow A ri B ro : T) (.arrowArgument 0) := fun _ _ h => h
  have seen := (producerLeAt_iff_probe _ _ _).mp left e _ accepts
  obtain ⟨C,found,yes⟩ := (probe_exact Q r e 0).mp seen
  refine ⟨C,found,(meet_at _ _ _).mpr yes,?_⟩
  have readable := (C681.ArgumentProjection.branch_forces Q A r).mp (by
    intro g k has
    have next := (producerLeAt_iff_probe _ _ _).mp right g (.arrowArgument k) has
    exact (producerLeAt_iff_probe _ _ _).mpr next)
  exact readable C found

/-- Outer effect rows are unrestricted: the obstruction is in the handler's
actual argument branches, not just its known operation-effect output. -/
def ClosedArguments (Q : T) : Prop :=
  ∀ C ∈ branches Q, ∀ d ∈ C, EmptyRows.Empty d

theorem no_closed_argument_producer (key : Nat) (Q : T) (ok : ClosedArguments Q) :
    ¬ (ProducerLeAt rowLe 2 Q (Common.observeTy 4 (HandlerExact.least key).1) ∧
       ProducerLeAt rowLe 2 (Common.observeTy 4 (HandlerExact.least key).1) Q) := by
  rintro ⟨left,right⟩
  let A := Common.observeTy 3 HandlerExact.response.bound
  obtain ⟨C,known,up,down⟩ := recover_branch Q A
    (Common.observeTy 3 C680.FreeAxisFamily.unitTy)
    Common.rowEmpty (C680.FreeAxisFamily.row key) 1 left right
  exact NestedPoleBarrier.no_empty_response (branchMeet C) (EmptyRows.meet_empty C (ok C known)) ⟨down,up⟩

theorem no_closed_handler_term (key : Nat) (t : ClosedDepth.Code) :
    ¬ Common.Equivalent (ClosedDepth.denote t) (HandlerExact.least key).1 := by
  intro same
  have empty := TermBoundary.observed_empty Empty.elim (fun x => x.elim) (fun x => x.elim) t 4
  exact no_closed_argument_producer key _ (EmptyRows.branch_empty _ empty)
    ⟨same.1 4 2,same.2 4 2⟩

theorem exact_after_grounding {α : Type} (t : Core.PresenceGeneration.TyTerm α)
    (sub : α → Core.PresenceGeneration.CompTerm Empty) :
    (∀ v, Common.Subtype (t.eval Common.model
      (fun a => (sub a).eval Common.model Empty.elim)) (Yulang.I143.C684.ConflictTag.family v)) ↔
      ClosedCompare.check (t.subst sub) = true := by
  rw [← Core.PresenceGeneration.TyTerm.eval_subst]
  exact ClosedCompare.exact_original (t.subst sub)

/-- A family whose instantiated value types satisfy the closed-argument
restriction cannot read back all declared outputs of this handler. This
hypothesis is not asserted for every existing solver scheme. -/
theorem no_closed_argument_readback {ι : Type} (key : Nat)
    (offers : ι → CommonEffectRequestGeneration.Computation)
    (emptyArgs : ∀ a, ClosedArguments (Common.observeTy 4 (offers a).1)) :
    ¬ ∀ out, Yulang.I142.C677.Declarative (Yulang.I143.C682.Actual.input key HandlerExact.authored) out →
      ∃ a, Common.CompEquivalent (offers a) out := by
  intro all
  obtain ⟨a,cmp⟩ := all _ (HandlerExact.typed_least key)
  exact no_closed_argument_producer key _ (emptyArgs a) ⟨cmp.1.1 4 2,cmp.1.2 4 2⟩

end Yulang.I143.C685.HandlerPoleBarrier
