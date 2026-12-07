import Yulang.I142ResolvedCore677

namespace Yulang.I142.C677.Audit

open Yulang.I141.C675 (Resolved Outcome)
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (CompTerm)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def ping : Declaration Empty := ⟨0, 19, [], .base .unit, .base .bool⟩
private def pong : Declaration Empty := ⟨0, 23, [], .base .unit, .base .bool⟩
private def pureGate : External :=
  ⟨.arrow (.base .bool) .empty (.base .bool) .empty, []⟩
private def effectful : External := ⟨.base .int, [19]⟩
private def action : Resolved 1 := .request 0 (.lit .unit)
private def handles (op : Nat) : Resolved 1 :=
  .handler .all op action (.var 0) (.lit .bool)
private def deniedArm : Resolved 1 := .handler (.only [23]) 0 action (.var 0) (.lit .bool)
private def atPure (e : Resolved 1) : Input 1 := ⟨[ping, pong], [pureGate], .app (.var 0) e⟩
private def collidedKeys : Input 1 :=
  ⟨[ping, { pong with key := ping.key }], [pureGate], .app (.var 0) (handles 1)⟩
private def externalLet : Input 1 := ⟨[ping, pong], [effectful], .letE (.var 0) (.lit .unit)⟩
private def externalLetPureConsumer : Input 1 :=
  ⟨[ping, pong], [⟨.arrow (.base .unit) .empty (.base .unit) .empty, []⟩, effectful],
    .app (.var 0) (.letE (.var 1) (.lit .unit))⟩

private def accepts (input : Input scopes) : Bool := !(infer input).alternatives.isEmpty

private def rejects (input : Input scopes) : Bool :=
  match infer input with
  | .rejected => true
  | _ => false

private def malformed (input : Input scopes) : Bool :=
  match infer input with
  | .malformedDeclarations => true
  | _ => false

#guard accepts (atPure (handles 0))
#guard rejects (atPure (handles 1))
#guard malformed collidedKeys
#guard collidedKeys.declarations.wellKinded
#guard rejects (atPure deniedArm)
#guard accepts externalLet
#guard rejects externalLetPureConsumer
#guard accepts (⟨[ping, pong], [], .app (.lam (.var 0)) action⟩ : Input 1)
#guard rejects (⟨[ping, pong], [], .app (.lit .int) action⟩ : Input 1)
#guard rejects (atPure (.handler .all 0 (.boundary (.protect 0 (.only [])) action)
  (.var 0) (.lit .bool)))
#guard accepts (atPure (.handler .all 0 (.boundary (.release 0 (.only []))
  (.boundary (.protect 0 (.only [])) action)) (.var 0) (.lit .bool)))

theorem collided_table_outside_contract : ¬ collidedKeys.Admissible := by
  unfold Input.Admissible collidedKeys
  decide +kernel

theorem permission_edit_keeps_coreView : deniedArm.coreView = (handles 0).coreView := rfl

theorem external_let_has_actual_alternative : ∃ a, a ∈ (infer externalLet).alternatives := by
  have h : (infer externalLet).alternatives.isEmpty = false := by decide +kernel
  cases he : (infer externalLet).alternatives with
  | nil => simp [he] at h
  | cons a rest => exact ⟨a, by simp⟩

private def representative (a : Yulang.I141.C675.Alternative scopes) : Computation :=
  a.instantiate (fun _ => Common.rowEmpty) (⟨fun _ => .bottom, fun _ => .bottom⟩)

-- Look at the actual first returned alternative, with legitimate free parameters.
private def firstResult : Option Computation :=
  (infer externalLet).alternatives.head?.map representative

private def baseMask : CommonFinite.Ty Common.Row → Option Nat
  | .base .unit => some 1
  | .base .int => some 2
  | .base .bool => some 4
  | .base .str => some 8
  | .bottom => some 0
  | .top => some 15
  | .union a b => return (← baseMask a) ||| (← baseMask b)
  | .inter a b => return (← baseMask a) &&& (← baseMask b)
  | _ => none

/-- Inspect the actual first readback under empty/bottom free parameters.
Only the finite Boolean algebra of scalar syntax is used for this control. -/
theorem external_let_readback_is_scalar_unit :
    firstResult.bind (fun t => baseMask (Common.observeTy 0 t.1)) = some 1 := by
  decide +kernel

private abbrev chosenAlt : Yulang.I141.C675.Alternative 1 :=
  (infer externalLet).alternatives.head (by decide +kernel)

private abbrev flow := chosenAlt.scheme.rows.rows
private abbrev width := chosenAlt.scheme.rows.slots

private def v0 : Fin width := ⟨0, by decide +kernel⟩
private def v1 : Fin width := ⟨1, by decide +kernel⟩
private def v2 : Fin width := ⟨2, by decide +kernel⟩
private def v4 : Fin width := ⟨4, by decide +kernel⟩
private def v5 : Fin width := ⟨5, by decide +kernel⟩
private def io : Common.Occurrence := (19, [0])
private def zeros : Fin width → Common.Row := fun _ => Common.rowEmpty

open CommonSignedChoicePreparation (Clause)

private theorem externalRowStep (model : flow.Models
    (CommonSignedChoiceSolver.instantiateRows flow zeros))
    (i : Nat) (bound : i < flow.clauses.length)
    (src dst : Fin width)
    (hs : (flow.clauses[i]'bound).source = src)
    (ht : (flow.clauses[i]'bound).targets = [dst])
    (ha : (flow.clauses[i]'bound).action = .identity)
    (present : CommonSignedChoiceSolver.instantiateRows flow zeros src io) :
    CommonSignedChoiceSolver.instantiateRows flow zeros dst io := by
  have hm : (flow.clauses[i]'bound) ∈ flow.clauses := List.getElem_mem bound
  obtain ⟨slot, listed, hslot⟩ := model.1 _ hm io io (hs.symm ▸ present) (by rw [ha]; rfl)
  rw [ht, List.mem_singleton] at listed
  simpa only [listed] using hslot

/-- The head occurs in a concrete instance of an actual returned alternative.
The audited single-target identity path is 2 → 1 → 5 → 4 → 0. -/
theorem external_let_readback_has_io :
    (representative chosenAlt).2 (19, [0]) := by
  have m := CommonSignedChoiceSolver.instantiate_models flow zeros (by decide +kernel)
  have seeds : (v2, io) ∈ flow.heads := by decide +kernel
  have h2 := m.2 _ seeds
  have h1 := externalRowStep m 0 (by decide +kernel) v2 v1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h2
  have h5 := externalRowStep m 4 (by decide +kernel) v1 v5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h1
  have h4 := externalRowStep m 2 (by decide +kernel) v5 v4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h5
  have h0 := externalRowStep m 6 (by decide +kernel) v4 v0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h4
  change CommonSignedChoiceSolver.instantiateRows flow zeros
    (chosenAlt.scheme.rows.input (Fin.last chosenAlt.clause.locals)) io
  have hIndex : chosenAlt.scheme.rows.input (Fin.last chosenAlt.clause.locals) = v0 :=
    by decide +kernel
  rw [hIndex]
  exact h0

private theorem reach_preserves_io
    {start target : Fin width} {first last : Common.Occurrence}
    (h : CommonSignedChoiceSolver.Reach flow.clauses zeros start first target last) :
    first = last := by
  have good : (flow.clauses.all (fun e => decide (e.action = .identity))) = true :=
    by decide +kernel
  induction h with
  | refl => rfl
  | next previous listed same runs selected ih =>
    have action := of_decide_eq_true (List.all_eq_true.mp good _ listed)
    rw [action] at runs
    exact ih.trans (Option.some.inj runs)

/-- No non-io occurrence is possible in this concrete all-empty-row instance.
This is verification of one readback, not of all inferred schemes. -/
theorem external_let_readback_exact_row (occurrence : Common.Occurrence) :
    (representative chosenAlt).2 occurrence ↔ occurrence = (19, [0]) := by
  constructor
  · intro present
    change CommonSignedChoiceSolver.instantiateRows flow zeros _ occurrence at present
    obtain ⟨start, first, safe, source, path⟩ := present
    rcases source with impossible | seed
    · exact False.elim impossible
    · have its : flow.heads = [(v2, io)] := by decide +kernel
      rw [its, List.mem_singleton, Prod.mk.injEq] at seed
      exact (reach_preserves_io path).symm.trans seed.2
  · rintro rfl
    exact external_let_readback_has_io

end Yulang.I142.C677.Audit

#print axioms Yulang.I142.C677.ResolvedRecursiveCoreSoundnessI142C677
#print axioms Yulang.I142.C677.Audit.collided_table_outside_contract
#print axioms Yulang.I142.C677.Audit.permission_edit_keeps_coreView
#print axioms Yulang.I142.C677.Audit.external_let_has_actual_alternative
#print axioms Yulang.I142.C677.Audit.external_let_readback_has_io

#print axioms Yulang.I142.C677.Audit.external_let_readback_is_scalar_unit
#print axioms Yulang.I142.C677.Audit.external_let_readback_exact_row
