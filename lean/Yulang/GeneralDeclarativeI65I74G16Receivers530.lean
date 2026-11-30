import Yulang.GeneralDeclarativeI65I74G16Origin530

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 NamedMixedOutput401
  NamedMixedReceipt401 sourceRead401 evaluateMixedRhs401 named_mixed_output_is_fixed_equation401
  mixedRhsNeeds401 mixed_reads_are_exact_original_variables401)
open GeneralDeclarations (OutputBinder Equation Clause)
open GeneralDeclarationPatterns (normalize)
open CommonRoleOutermostResolver (Tree Dictionary Summarizes)
open CommonDeclaredNominalInspection (Kind)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem eventRow)
open WhereAssociated432 (ActualWhereTraceAt432 selected_parent_uses_actual_child_trace432
  original_sibling_named_output_uses_parent_target432)

structure OriginalParentUse530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (binder : OutputBinder) (body : Equation) where
  output : Fin p.old.root.demand.outputs.length
  literal : (x.event.outputs output).body = .explicit body
  used : binder.name ∈ (normalize body.rhs).variables

/-- The existing original B6 annotation, instantiated at exactly the lexical
slots at the output that mentions the binder, is the parent receipt. This does
not equate the value returned by the full parent RHS to the child value. -/
theorem parent_eval_and_lexical_slot_are_from_the_same_original_body530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body)
    (u : OriginalParentUse530 x binder body) (m : Model) :
    (∀ k : Kind, sourceRead401 m (x.event.frame.slots (x.event.outputs u.output).body)
       k binder.name () = some (m.assignment a.origin.output.target)) ∧
    ∃ ty, (x.event.outputs u.output).receipt.actualEquation m =
      some (p.old.root.demand.outputs[u.output].target,ty) ∧
      evaluateMixedRhs401 (sourceRead401 m (x.event.frame.slots (x.event.outputs u.output).body))
        (x.event.outputs u.output).plan = some ty := by
  exact ⟨fun k => by simpa only [u.literal] using actual_original_producer_recovers_lexical_read530 a m k,
    named_mixed_output_is_fixed_equation401 (x.event.outputs u.output) m⟩

/-- The used name occurs in the actual typed plan, with the kind read
by that plan, and not merely in an untyped substitute body. -/
theorem authored_parent_plan_really_reads_the_declared_slot530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body)
    (u : OriginalParentUse530 x binder body) (m : Model) :
    ∃ k : Kind, (binder.name,k) ∈ mixedRhsNeeds401 (x.event.outputs u.output).plan ∧
      sourceRead401 m (x.event.frame.slots (x.event.outputs u.output).body) k binder.name () =
        some (m.assignment a.origin.output.target) := by
  have h : binder.name ∈ (mixedRhsNeeds401 (x.event.outputs u.output).plan).map Prod.fst := by
    rw [mixed_reads_are_exact_original_variables401,u.literal]
    exact u.used
  obtain ⟨⟨n,k⟩,mem,same⟩ := List.mem_map.mp h
  change n = binder.name at same
  subst n
  exact ⟨k,mem,(parent_eval_and_lexical_slot_are_from_the_same_original_body530 a u m).1 k⟩

/-- Original sibling occurrence and output are not identified by B6 result
or shared target. Its own exact diagnostics must contain a completed Event. -/
structure OriginalSiblingUse530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body) where
  clauseOrdinal : Nat
  different : clauseOrdinal ≠ a.origin.clauseOrdinal
  clause : Clause
  atClause : x.event.frame.decl.requirements[clauseOrdinal]? = some clause
  output : Fin (x.event.frame.whereFor clause).demand.outputs.length
  equation : Equation
  atOutput : clause.outputs[output.val]? = some equation
  literal : equation.rhs = .var binder.name
  tree : Tree
  dictionary : Dictionary
  event : Event p.old.state ⟨p.old.root.occurrence ++ [clauseOrdinal],(x.event.frame.whereFor clause).demand⟩
  trace : SourceTrace R p.old.state _ tree (some event)
  actual : ActualWhereTraceAt432 x.trace clauseOrdinal trace
  completed : Summarizes tree (.selected dictionary)

theorem actual_sibling_reads_the_same_old_target_at_a_distinct_source_occurrence530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} {a : OriginalProducer530 x binder body}
    (u : OriginalSiblingUse530 a) :
    (eventWrite530 u.event u.output).occurrence ≠ a.write.occurrence ∧
    (eventWrite530 u.event u.output).target.name = u.equation.name ∧
    (eventWrite530 u.event u.output).target.target = a.origin.output.target := by
  obtain ⟨requested,_,atOut,name,target⟩ :=
    original_sibling_named_output_uses_parent_target432 x.event.frame a.bound u.atClause u.atOutput u.literal
  have atIndex : (x.event.frame.whereFor u.clause).demand.outputs[u.output] = requested :=
    (List.getElem?_eq_some_iff.mp atOut).2
  refine ⟨?_,?_,?_⟩
  · change p.old.root.occurrence ++ [u.clauseOrdinal] ≠
        p.old.root.occurrence ++ [a.origin.clauseOrdinal]
    simpa using u.different
  · exact (congrArg GeneralSourceState.Output.name atIndex).trans name
  · exact (congrArg GeneralSourceState.Output.target atIndex).trans
      (target.trans (actual_original_producer_keeps_lexical_location_and_request530 a).2.2.2.2.symm)

/-- Find the sibling by the literal child index and its source
completion, not by searching for a row with equal output data. -/
theorem original_named_sibling_from_actual_selected_where_summary530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body)
    {key : Nat} {ds : List Dictionary}
    (summary : Summarizes x.report.tree (.selected (.node key ds)))
    {ci oi : Nat} {clause : Clause} {equation : Equation}
    (diff : ci ≠ a.origin.clauseOrdinal)
    (atC : x.event.frame.decl.requirements[ci]? = some clause)
    (atE : clause.outputs[oi]? = some equation)
    (literal : equation.rhs = .var binder.name) :
    ∃ u : OriginalSiblingUse530 a, u.clauseOrdinal = ci ∧ u.output.val = oi ∧
      ds[ci]? = some u.dictionary := by
  obtain ⟨_,atRequest,atOut,_,_⟩ :=
    original_sibling_named_output_uses_parent_target432 x.event.frame a.bound atC atE literal
  obtain ⟨t,d,e,tr,atSource,atSummary,meaning⟩ :=
    selected_parent_uses_actual_child_trace432 x.trace summary atRequest
  exact ⟨⟨ci,diff,clause,atC,⟨oi,(List.getElem?_eq_some_iff.mp atOut).1⟩,equation,atE,
    literal,t,d,e,tr,atSource,meaning⟩,rfl,rfl,atSummary⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
