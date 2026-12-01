import Yulang.GeneralDeclarativeI65I74G11ExplicitGoal525

namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401)
open GeneralDeclarations (Equation)
open GeneralDictionaryAssociatedProvenance (Body Supplies)
open RetainedFull445 (FullProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509 appending_original_target_rows_keeps_all_old_constraints509)
open WholeMerge517 (readAllOriginalOutputs518 all_named_outputs_read_back_from_their_real_frame518)

def isExplicit525 : Body → Bool
  | .explicit _ => true
  | .default _ _ _ => false

theorem explicit_body_test_iff_original_equation525 (body : Body) :
    isExplicit525 body = true ↔ ∃ eq : Equation, body = .explicit eq := by
  cases body <;> simp [isExplicit525]

def produceExplicitRows525 {p : FullProblem}
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified) :
    Option (List (RetainedEquation p.old.state)) := do
  let out ← readAllOriginalOutputs518 f ident
  if ∀ i, isExplicit525 (out i).body = true then
    some (List.ofFn (fun i => ⟨p.old.root,f,i,out i⟩))
  else none

theorem explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525
    {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (rows : List (RetainedEquation p.old.state)) :
    produceExplicitRows525 f ident = some rows ↔ ExactExplicitRows525 f rows := by
  constructor
  · intro ok
    obtain ⟨out,_,run⟩ := Option.bind_eq_some_iff.mp ok
    split at run
    · rename_i h
      exact ⟨out,fun i => (explicit_body_test_iff_original_equation525 _).mp (h i),
        (Option.some.inj run).symm⟩
    · cases run
  · rintro ⟨out,reported,rfl⟩
    have every : ∀ i, isExplicit525 (out i).body = true :=
      fun i => (explicit_body_test_iff_original_equation525 _).mpr (reported i)
    simp [produceExplicitRows525,all_named_outputs_read_back_from_their_real_frame518 f ident out,every]

def checkExplicitWrites525 {p : FullProblem}
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (target : List Check408.Write) : Bool :=
  ((produceExplicitRows525 f ident).map fun rows => WhereAssociated432.compareWrites432 target
    (rows.map decodeRowWrite509)).getD false

theorem explicit_report_acceptance_is_exact_for_the_whole_unpermuted_source_tape525
    {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (writes : List Check408.Write) :
    checkExplicitWrites525 f ident writes = true ↔
    ∃ rows, ExactExplicitRows525 f rows ∧ writes = rows.map decodeRowWrite509 := by
  constructor
  · intro yes
    cases run : produceExplicitRows525 f ident with
    | none => simp [checkExplicitWrites525,run] at yes
    | some rows =>
      exact ⟨rows,(explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525 ..).mp run,
        (WhereAssociated432.compare_writes_exact432 ..).mp (by simpa [checkExplicitWrites525,run] using yes)⟩
  · rintro ⟨rows,actual,rfl⟩
    simp [checkExplicitWrites525,
      (explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525 f ident rows).mpr actual,
      WhereAssociated432.compare_writes_exact432]

theorem the_original_explicit_body_at_each_output_is_written_and_evaluated_at_that_same_fixed_target525
    {p : FullProblem} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {rows : List (RetainedEquation p.old.state)} (h : ExactExplicitRows525 f rows) :
    OriginalExplicitMeaning525 f rows := by
  obtain ⟨out,explicit,rfl⟩ := h
  refine ⟨by simp,?_⟩
  intro i
  obtain ⟨eq,body⟩ := explicit i
  have source := (out i).supplied
  rw [body] at source
  have atWritten : eq ∈ f.decl.associated := by
    cases source with
    | explicit _ h _ => exact h
  have row : (List.ofFn fun j => (⟨p.old.root,f,j,out j⟩ : RetainedEquation p.old.state))[i.val]? =
    some ⟨p.old.root,f,i,out i⟩ := by simp
  refine ⟨out i,eq,body,atWritten,row,?_,fun m => GeneralDeclarativeI65.named_mixed_output_is_fixed_equation401 (out i) m⟩
  rw [List.getElem?_map,row,Option.map_some]
  simp [decodeRowWrite509,RetainedEquation.occurrence,RetainedEquation.declarationOrdinal,RetainedEquation.body,RetainedEquation.rhs,body]

theorem fixed_G11_goal_for_all_original_typed_explicit_outputs525 : G11Goal := by
  intro p f ident
  exact ⟨produceExplicitRows525 f ident,checkExplicitWrites525 f ident,
    explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525 f ident,
    explicit_report_acceptance_is_exact_for_the_whole_unpermuted_source_tape525 f ident,
    fun _ h => the_original_explicit_body_at_each_output_is_written_and_evaluated_at_that_same_fixed_target525 h,
    fun rows _ m => appending_original_target_rows_keeps_all_old_constraints509 p rows m⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
