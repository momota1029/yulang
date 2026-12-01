import Yulang.GeneralDeclarativeI65I74G21OlderArrowBindingOrigin549
import Yulang.GeneralDeclarativeI65I74G21OriginalResolvedBindingBoundary549

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model Fits)

abbrev OlderBindingDeclarations := List (Nat × TyTerm Nat)

def originsAt (decls : OlderBindingDeclarations) (n : Nat) : OlderBindingDeclarations :=
  decls.filter (fun e => e.1 == n)

def uniqueOlderBindingOrigin (decls : OlderBindingDeclarations) (n : Nat) : Option (TyTerm Nat) :=
  match originsAt decls n with
  | [entry] => some entry.2
  | _ => none

def OlderBindingProvenance (decls : OlderBindingDeclarations)
    (old seed : AuthoredAssignment541) : Prop :=
  ∀ entry ∈ decls, (seed entry.1).1 = entry.2.eval CommonNominalFullCarrier.model old

theorem a_chosen_older_declaration_is_really_written_for_the_same_original_value_name
    (decls : OlderBindingDeclarations) (n : Nat) (t : TyTerm Nat)
    (got : uniqueOlderBindingOrigin decls n = some t) :
    (n,t) ∈ decls := by
  unfold uniqueOlderBindingOrigin at got
  split at got
  next entry h =>
    have inside : entry ∈ originsAt decls n := by rw [h]; exact List.Mem.head _
    have e : entry.1 = n := beq_iff_eq.mp (List.mem_filter.mp inside).2
    have value := Option.some.inj got
    have pair : entry = (n,t) := Prod.ext e value
    rw [← pair]
    exact (List.mem_filter.mp inside).1
  next => cases got

def bindingFromOlderOrigin (decls : OlderBindingDeclarations) (oldPayloads : Nat → Option GroundPayloadCode)
    (oldRows : Nat → Option ResolvedEffectTree) (n : Nat) : Option ResolvedArrowBinding := do
  let t ← uniqueOlderBindingOrigin decls n
  readOlderResolvedArrow oldPayloads oldRows t

theorem every_reified_binding_is_an_old_origin_for_the_unchanged_current_value
    (decls : OlderBindingDeclarations) (op : Nat → Option GroundPayloadCode)
    (orr : Nat → Option ResolvedEffectTree) {old seed : AuthoredAssignment541}
    (prov : OlderBindingProvenance decls old seed)
    (types : groundedValueFrame op old) (rows : OlderResolvedRowFrame orr old) :
    ResolvedBindingFrame (bindingFromOlderOrigin decls op orr) seed := by
  intro n b got
  unfold bindingFromOlderOrigin at got
  obtain ⟨t,choose,decoded⟩ := Option.bind_eq_some_iff.mp got
  exact (prov _ (a_chosen_older_declaration_is_really_written_for_the_same_original_value_name decls n t choose)).trans
    (an_older_written_arrow_is_reified_only_with_its_original_meaning_and_both_rows_closed op orr types rows decoded).1

def answerWithOlderArrowOrigin (s : State) (seed : Model) (decls : OlderBindingDeclarations)
    (old : AuthoredAssignment541) (op cp : Nat → Option GroundPayloadCode)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (oldType : groundedValueFrame op old) (nowType : groundedValueFrame cp seed.assignment)
    (oldRow : OlderResolvedRowFrame oldRows old) (depth : Nat) (q : SourceQuery) : Option Answer :=
  answerOriginalWithBalancedLocalEvidence s seed
    (offerResolvedArrowBinding (bindingFromOlderOrigin decls op oldRows) cp
      (every_reified_binding_is_an_old_origin_for_the_unchanged_current_value decls op oldRows prov oldType oldRow)
      nowType) depth q

theorem an_older_origin_for_another_value_name_cannot_supply_this_binding
    (decls : OlderBindingDeclarations) (op : Nat → Option GroundPayloadCode)
    (orr : Nat → Option ResolvedEffectTree) (n : Nat)
    (absent : ∀ t, (n,t) ∉ decls) :
    bindingFromOlderOrigin decls op orr n = none := by
  unfold bindingFromOlderOrigin
  cases h : uniqueOlderBindingOrigin decls n with
  | none => rfl
  | some t => exact False.elim (absent t
      (a_chosen_older_declaration_is_really_written_for_the_same_original_value_name decls n t h))

end Yulang.G21OriginalKind535.FixedEffect545
