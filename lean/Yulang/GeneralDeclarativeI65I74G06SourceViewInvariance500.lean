import Yulang.GeneralDeclarativeI65I74G06FixedGoal500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Tag Knows knows_mono)
open GeneralDeclarativeWitnessOrigins350 (Table)

theorem g06_original_lower_knowledge_depends_only_on_same_supported_rows500
    {p : FullProblem} {doneFirst doneLast : Nat → Prop}
    (first : Supported p.old.state.core.current.ordinary doneFirst)
    (last : Supported p.old.state.core.current.ordinary doneLast)
    (same : ∀ row : Equation, row ∈ (restriction first).equations ↔ row ∈ (restriction last).equations)
    (site : Nat) (tag : Tag) :
    Knows (restriction first) site tag ↔ Knows (restriction last) site tag :=
  ⟨knows_mono (s := restriction first) (t := restriction last) rfl fun e => (same e).mp,
   knows_mono (s := restriction last) (t := restriction first) rfl fun e => (same e).mpr⟩

theorem g06_original_local_meaning_respects_the_same_independent_source_view500
    {p : FullProblem} {doneFirst doneLast : Nat → Prop}
    (first : Supported p.old.state.core.current.ordinary doneFirst)
    (last : Supported p.old.state.core.current.ordinary doneLast)
    (same : ∀ row : Equation, row ∈ (restriction first).equations ↔ row ∈ (restriction last).equations)
    (allowed : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop)
    (report : G06Report498) :
    G06LocalMeaning498 first allowed known report ↔ G06LocalMeaning498 last allowed known report := by
  let agreed := g06_original_lower_knowledge_depends_only_on_same_supported_rows500 first last same
  cases report with
  | rawRoot => exact Iff.rfl
  | positiveMismatch _ => exact Iff.rfl
  | ready _ =>
    constructor
    · rintro ⟨safe,a,authorized,key,read,tag,yes⟩
      exact ⟨safe,a,authorized,key,read,tag,(agreed a.argument.lower tag).mp yes⟩
    · rintro ⟨safe,a,authorized,key,read,tag,yes⟩
      exact ⟨safe,a,authorized,key,read,tag,(agreed a.argument.lower tag).mpr yes⟩
  | delayed _ =>
    constructor
    · rintro ⟨safe,a,authorized,key,read,no⟩
      exact ⟨safe,a,authorized,key,read,fun tag yes => no tag ((agreed a.argument.lower tag).mpr yes)⟩
    · rintro ⟨safe,a,authorized,key,read,no⟩
      exact ⟨safe,a,authorized,key,read,fun tag yes => no tag ((agreed a.argument.lower tag).mp yes)⟩

/-- Two exact independent presentations need not accept the same literal
tokens. They accept exactly the same new reports with some finite witnesses. -/
theorem g06_same_original_reports_survive_independent_receipt_reencoding500
    {p : FullProblem} {one two : Table} {doneFirst doneLast : Nat → Prop}
    {first : Supported p.old.state.core.current.ordinary doneFirst}
    {last : Supported p.old.state.core.current.ordinary doneLast}
    (firstExact : G06SupportExact498 first one) (lastExact : G06SupportExact498 last two)
    (same : ∀ row : Equation, row ∈ (restriction first).equations ↔ row ∈ (restriction last).equations)
    {frameOne frameTwo : G06ReadFrame498 p} {allowed : G06FrameAuthority498 p}
    (frameOneExact : G06FrameInputExact498 frameOne allowed)
    (frameTwoExact : G06FrameInputExact498 frameTwo allowed)
    {conflictOne conflictTwo : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflictOneExact : G06ConflictInputExact498 first conflictOne known)
    (conflictTwoExact : G06ConflictInputExact498 last conflictTwo known)
    (r : G06Report498) :
    (∃ w, checkG06ConcreteEnvelope499 p one frameOne conflictOne (.inr r) (.inr w) = true) ↔
    (∃ w, checkG06ConcreteEnvelope499 p two frameTwo conflictTwo (.inr r) (.inr w) = true) :=
  (concrete_g06_local_entry_has_exact_original_wire_iff499 firstExact frameOneExact conflictOneExact r).trans
    ((g06_original_local_meaning_respects_the_same_independent_source_view500 first last same allowed known r).trans
      (concrete_g06_local_entry_has_exact_original_wire_iff499 lastExact frameTwoExact conflictTwoExact r).symm)

/-- The data in the local packet do not index the projected visibility
table. With the same readers, even an individual packet has identical
acceptance on two independently exact tables with the same backed rows. -/
theorem g06_same_literal_packet_is_invariant_under_exact_support_table_presentation500
    {p : FullProblem} {one two : Table} {doneFirst doneLast : Nat → Prop}
    {first : Supported p.old.state.core.current.ordinary doneFirst}
    {last : Supported p.old.state.core.current.ordinary doneLast}
    (firstExact : G06SupportExact498 first one) (lastExact : G06SupportExact498 last two)
    (same : ∀ row : Equation, row ∈ (restriction first).equations ↔ row ∈ (restriction last).equations)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (r : Sum Flat481.FlatReport G06Report498)
    (w : Sum Flat481.FlatWitness G06FiniteWitness498) :
    checkG06ConcreteEnvelope499 p one frame conflict r w =
      checkG06ConcreteEnvelope499 p two frame conflict r w := by
  have backed (slot : Nat) :
      OpenTail414.checkProjectedConstructor496 p.old.state.core.current.ordinary one slot =
      OpenTail414.checkProjectedConstructor496 p.old.state.core.current.ordinary two slot := by
    have exactFirst := g06_positive_lower_test_is_exact_for_independent_support498 firstExact slot
    have exactLast := g06_positive_lower_test_is_exact_for_independent_support498 lastExact slot
    have yes := exactFirst.trans ((exists_congr
      (g06_original_lower_knowledge_depends_only_on_same_supported_rows500 first last same slot)).trans
        exactLast.symm)
    cases h1 : OpenTail414.checkProjectedConstructor496 p.old.state.core.current.ordinary one slot <;>
      cases h2 : OpenTail414.checkProjectedConstructor496 p.old.state.core.current.ordinary two slot <;>
      simp_all
  have oneAttached := (OpenTail414.attachment_membership_guard_is_exact496 ..).mpr firstExact.1
  have twoAttached := (OpenTail414.attachment_membership_guard_is_exact496 ..).mpr lastExact.1
  cases r with
  | inl _ => cases w <;> rfl
  | inr report =>
    cases w with
    | inl _ => rfl
    | inr packet =>
      change checkG06LocalWire498 p one frame conflict checkG06ExactCorrelationNat499 report packet =
        checkG06LocalWire498 p two frame conflict checkG06ExactCorrelationNat499 report packet
      by_cases raw : checkG06ActualRawRoot498 p = true
      · simp [checkG06LocalWire498,raw]
      · simp only [checkG06LocalWire498,raw,oneAttached,twoAttached,ite_true]
        cases report with
        | rawRoot => rfl
        | positiveMismatch _ => rfl
        | delayed _ | ready _ =>
          cases used : frame packet.original with
          | none => simp [checkG06NamedAvailability498,used]
          | some a => simp [checkG06NamedAvailability498,used,backed a.argument.lower]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
