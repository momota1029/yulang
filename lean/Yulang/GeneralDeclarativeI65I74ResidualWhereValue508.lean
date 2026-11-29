import Yulang.GeneralDeclarativeI65I74ResidualNamedFixture508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeWhere319 (variables)
open GeneralDeclarativeHead320 (byMode read_sound variables_eq)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate value)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralDeclarativeExactDelete337 (subtract)
open CommonNominalFullCarrier (Equivalent)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

private theorem pairAt508 {α β : Type} {R : α → β → Prop} {xs ys x y}
    (pairs : All₂ R xs ys) (i : Nat) (h : xs[i]? = some x) (k : ys[i]? = some y) : R x y := by
  induction pairs generalizing i with
  | nil => cases i <;> contradiction
  | cons first rest ih =>
    cases i with
    | zero =>
      have sameX := Option.some.inj h
      have sameY := Option.some.inj k
      subst x
      subst y
      exact first
    | succ j => exact ih j h k

theorem the_selected_where_argument_has_literal_rhs_meaning_at_every_mode508
    {p : FullProblem} {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a)
    (ordered : G07WhereInputs508 u) (m : I72.Model) (fit : Fits p.old.state m) :
    let c := p.old.state.core.current
    ∃ code,
      translate (authoredRegistry c).constructors
        (interpretation c.environment.source.snapshot) u.pattern = some code ∧
      ∀ mode, Equivalent (m.assignment (byMode u.childArgument mode)).1
        (value (variables a.frame.names.input m.assignment) mode code) := by
  have localArg : WhereArg p.old.state.core.current.ordinary
      (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input
      u.childArgument u.pattern := pairAt508 ordered u.argumentIndex u.argumentAt u.patternAt
  obtain ⟨e,compiled,_,hlo,hmid,hhi⟩ := localArg
  refine ⟨e,compiled,?_⟩
  intro mode
  cases mode with
  | lower => exact read_sound hlo m.assignment fit.1.1
  | actual => exact read_sound hmid m.assignment fit.1.1
  | upper => exact read_sound hhi m.assignment fit.1.1

/-- For an actual literal where operand equal to the written tail binder,
the child receives exactly the subtraction of the original argument at
each of the three coordinates, not just a value of the same shape. -/
theorem an_actual_where_operand_spelled_as_the_tail_is_the_subtracted_argument508
    {p : FullProblem} {s : SourceLedger502 p} {a : OriginalResidualSite508 p} {lo hi : EndpointShape508}
    (u : OriginalResidualUse508 a) (written : u.pattern = .var a.binder)
    (ordered : G07WhereInputs508 u) (named : OriginalNamedSubtraction508 s a lo hi)
    (m : I72.Model) (fit : Fits p.old.state m) (mode : Mode) :
    Equivalent (m.assignment (byMode u.childArgument mode)).1
      (subtract a.labels (m.assignment (byMode a.input mode)).1) := by
  obtain ⟨code,compiled,sem⟩ :=
    the_selected_where_argument_has_literal_rhs_meaning_at_every_mode508 u ordered m fit
  rw [written] at compiled
  have actualCode : code = Expr.variable a.binder := (Option.some.inj compiled).symm
  subst code
  have arg := sem mode
  change Equivalent (m.assignment (byMode u.childArgument mode)).1
      (variables a.frame.names.input m.assignment mode a.binder) at arg
  rw [variables_eq] at arg
  exact eqv_trans arg (original_named_split_preserves_each_old_actual_capture_in_all_models508 named m fit mode)

namespace Fixture508

open GeneralDeclarativeEndpointRecord336 (interp)
open GeneralDeclarativeRecordResidual323 (withTail reconstruct_with_terminal)
open GeneralDeclarativeVisibleRecord326 (visible_spine)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralNominalCommonBridge (Assignment)

def baseAssignment508 : Assignment := fun _ => (.base .int,Common.rowEmpty)

def concreteNamedAssignment508 : Assignment := fun n =>
  if n = 0 then (interp baseAssignment508 (withTail (front508++tail508) (endCode508 .exact)),Common.rowEmpty)
  else if n = 3 then (interp baseAssignment508 (withTail tail508 (endCode508 .exact)),Common.rowEmpty)
  else if n = 21 ∨ n = 22 then
    (interp baseAssignment508 (withTail [(30,str508),(50,int508)] (endCode508 .exact)),Common.rowEmpty)
  else baseAssignment508 n

def concreteNamedModel508 : I72.Model := ⟨concreteNamedAssignment508,fun _ => none,fun _ => none⟩

theorem actual_named_where_fixture_has_a_real_old_model508 :
    Fits namedExample508.old.state concreteNamedModel508 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row present
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at present
    cases present
  · intro pair present
    change pair ∈ ([] : List (Nat × Nat)) at present
    cases present
  · intro row present
    let fields : CommonRoleCanonicalRows.Row Expr := [(20,int508),(30,str508),(40,int508),(50,int508)]
    have reconstructed := reconstruct_with_terminal baseAssignment508 fields [20,40] (endCode508 .exact)
      (by decide)
    have visible := visible_spine baseAssignment508 (front508++tail508) (endCode508 .exact)
    have split := eqv_trans visible reconstructed
    change row ∈ exactNamedRows508 at present
    simp only [exactNamedRows508,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl
    · exact eqv_refl _
    · exact eqv_refl _
    · exact split
    · exact eqv_refl _
    · exact split
    · exact eqv_refl _
  · intro row present
    change row ∈ [] at present
    cases present
  · intro row present
    change row ∈ [] at present
    cases present

theorem actual_named_where_fixture_also_fits_the_full_state508 :
    FitsFull namedExample508.state concreteNamedModel508 :=
  (fits_iff_fitsFull_liftState _ _).mp actual_named_where_fixture_has_a_real_old_model508

theorem exact_where_child_in_the_real_fixture_reads_its_original_subtraction508
    (m : I72.Model) (fit : Fits namedExample508.old.state m) (mode : Mode) :
    Equivalent (m.assignment (byMode actualUse508.childArgument mode)).1
      (subtract namedSite508.labels (m.assignment (byMode namedSite508.input mode)).1) :=
  an_actual_where_operand_spelled_as_the_tail_is_the_subtracted_argument508 actualUse508 rfl
    actual_residual_where_operand_is_originated_in_the_same_capture508
    the_named_fixture_has_an_independent_exact_selected_input_receipt508 m fit mode

theorem the_alternate_real_name_denotes_the_same_value_but_still_fails_the_receipt508 :
    Equivalent (concreteNamedModel508.assignment 21).1 (concreteNamedModel508.assignment 22).1 ∧
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      actualUse508.key (namedWire508 4 5) = false :=
  ⟨eqv_refl _,actual_named_where_checks_original_slot_not_merely_equal_residual_bytes508.2.1⟩

end Fixture508
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
