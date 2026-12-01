import Yulang.GeneralDeclarativeI65I74OriginalCorrelationRouting507
import Yulang.GeneralDeclarativeI65I74G06ConcreteEntry499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open OpenTail414 (checkProjectedConstructor496)

/-- A positive wire producer at one already supplied source receipt.
'Ready' and 'delayed' retain exactly the old support test. Failure is
absence of this evidence, not a new validity or rejection classification. -/
def findOriginalNamedWitness507 (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (key : G06SiteKey498) (ready : Bool) (original : List Nat) : Option G06FiniteWitness498 := do
  let site ← frame original
  if site.key = key ∧ checkProjectedConstructor496 p.old.state.core.current.ordinary t site.argument.lower = ready then
    let packet ← findDeclaredCorrelationAtOriginalFrame507 site
    pure ⟨original,packet⟩
  else none

theorem generated_named_witness_retains_receipt_and_passes_old_check507
    (p : FullProblem) (t : Table) (f : G06ReadFrame498 p) (key : G06SiteKey498) (ready : Bool)
    (original : List Nat) {w : G06FiniteWitness498}
    (found : findOriginalNamedWitness507 p t f key ready original = some w) :
    w.original = original ∧ checkG06NamedAvailability498 p t f checkG06ExactCorrelationNat499 key ready w = true := by
  unfold findOriginalNamedWitness507 at found
  change (Option.bind _ (fun site => if site.key = key ∧
    checkProjectedConstructor496 p.old.state.core.current.ordinary t site.argument.lower = ready then
    Option.bind (findDeclaredCorrelationAtOriginalFrame507 site) (fun tok =>
    some (⟨original,tok⟩ : G06FiniteWitness498)) else none)) = _ at found
  obtain ⟨site,read,found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · rename_i guard
    obtain ⟨token,ht,found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact ⟨rfl,by simp [checkG06NamedAvailability498,read,guard.1,guard.2,
      returned_original_correlation_packet_passes_unchanged_nat_checker507 ht]⟩
  · contradiction

/-- The universal claim is equality with the existing checker for a fixed
original receipt, not completeness of the outside authorization ledger. -/
theorem generated_named_witness_exactly_replaces_supplied_local_data507
    (p : FullProblem) (t : Table) (f : G06ReadFrame498 p) (key : G06SiteKey498) (ready : Bool)
    (original : List Nat) :
    (findOriginalNamedWitness507 p t f key ready original).isSome = true ↔
      ∃ data, checkG06NamedAvailability498 p t f checkG06ExactCorrelationNat499 key ready ⟨original,data⟩ = true := by
  constructor
  · intro h
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp h
    rcases w with ⟨src,data⟩
    obtain ⟨same,ok⟩ := generated_named_witness_retains_receipt_and_passes_old_check507 p t f key ready original found
    change src = original at same
    subst src
    exact ⟨data,ok⟩
  · rintro ⟨data,ok⟩
    unfold checkG06NamedAvailability498 at ok
    cases read : f original with
    | none => simp [read] at ok
    | some site =>
      simp only [read,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨tok,ht⟩ := Option.isSome_iff_exists.mp
        ((constructive_original_correlation_at_fixed_frame_is_exact507 site).mpr
        ((g06_exact_nat_wire_is_an_unrestricted_original_correlation_iff499 site).mp ⟨data,ok.2.1⟩))
      simp [findOriginalNamedWitness507,read,ok.1,ok.2.2,ht]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
