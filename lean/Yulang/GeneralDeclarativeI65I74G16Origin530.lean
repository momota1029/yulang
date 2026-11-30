import Yulang.GeneralDeclarativeI65I74G16Wire530
import Yulang.GeneralDeclarativeI65I74G15ExactSource529
import Yulang.GeneralDeclarativeI65I74StructuralWhereDeclaredOutput432

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393 OriginalWhereBinder395)
open GeneralDeclarations (OutputBinder Equation)
open CommonRoleOutermostResolver (Tree Dictionary Summarizes)
open CommonDeclaredNominalInspection (Kind)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem)
open WhereAssociated432 (ActualWhereTraceAt432 actual_where_trace_at_keeps_original_request432
  selected_parent_uses_actual_child_trace432 original_binder_reserves_the_named_shared_target432)

/-- Independent evidence: the declared reservation and the actual
completed child at that literal position of the elected source. -/
structure OriginalProducer530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (binder : OutputBinder) (body : Equation) where
  origin : OriginalWhereBinder395 x.event.frame binder body
  bound : binder ∈ x.event.frame.decl.outputBinders
  childTree : Tree
  childDictionary : Dictionary
  event : Event p.old.state origin.child
  trace : SourceTrace R p.old.state origin.child childTree (some event)
  actual : ActualWhereTraceAt432 x.trace origin.clauseOrdinal trace
  completed : Summarizes childTree (.selected childDictionary)

def OriginalProducer530.write {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body) :=
  eventWrite530 a.event a.origin.outputIndex

theorem actual_original_producer_keeps_lexical_location_and_request530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body) :
    x.event.kids[a.origin.clauseOrdinal]? = some a.origin.child ∧
    a.write.occurrence = p.old.root.occurrence ++ [a.origin.clauseOrdinal] ∧
    a.write.outputOrdinal = a.origin.outputOrdinal ∧ a.write.target = a.origin.output ∧
    a.origin.output.target = x.event.frame.names.output binder.name := by
  exact ⟨actual_where_trace_at_keeps_original_request432 a.actual,rfl,rfl,
    (List.getElem?_eq_some_iff.mp a.origin.outputAt).2,
    original_binder_reserves_the_named_shared_target432 a.origin a.bound⟩

theorem actual_original_producer_recovers_lexical_read530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body)
    (m : Model) (kind : Kind) :
    sourceRead401 m (x.event.frame.slots (.explicit body)) kind binder.name () =
      some (m.assignment a.origin.output.target) := by
  simp [sourceRead401,a.origin.slot]

/-- A selected diagnostic summary supplies the actual source proof at the
binder's genuine location. No parent output check or model is needed. -/
theorem original_binder_from_actual_selected_where_summary530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    {binder : OutputBinder} {body : Equation} (origin : OriginalWhereBinder395 x.event.frame binder body)
    (bound : binder ∈ x.event.frame.decl.outputBinders)
    {key : Nat} {ds : List Dictionary}
    (summary : Summarizes x.report.tree (.selected (.node key ds))) :
    ∃ a : OriginalProducer530 x binder body, a.origin = origin ∧
      ds[origin.clauseOrdinal]? = some a.childDictionary := by
  have here : x.event.kids[origin.clauseOrdinal]? = some origin.child := origin.child_position
  obtain ⟨t,d,e,tr,atSource,atSummary,meaning⟩ :=
    selected_parent_uses_actual_child_trace432 x.trace summary here
  exact ⟨⟨origin,bound,t,d,e,tr,atSource,meaning⟩,rfl,atSummary⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
