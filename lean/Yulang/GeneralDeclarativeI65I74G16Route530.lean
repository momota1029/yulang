import Yulang.GeneralDeclarativeI65I74G16Receivers530

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (OutputBinder Equation)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem eventRow)

/-- Only the original parent output or an actual distinct sibling's
named output can receive this handoff. A finish does not confer
authority to enable a fresh output or to schedule any occurrence. -/
inductive OriginalRoute530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    | parent {binder : OutputBinder} {body : Equation}
        (a : OriginalProducer530 x binder body) (u : OriginalParentUse530 x binder body)
    | sibling {binder : OutputBinder} {body : Equation}
        (a : OriginalProducer530 x binder body) (u : OriginalSiblingUse530 a)

def producerWire530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} (a : OriginalProducer530 x binder body)
    (di : Option Nat) (oi : Nat) (w : Check408.Write) : HandoffWire530 :=
  ⟨⟨p.old.root.occurrence,binder.name,binder.clause,a.origin.clauseOrdinal,a.origin.outputOrdinal,di,oi⟩,
    a.write,w⟩

def OriginalRoute530.wire {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f} :
    OriginalRoute530 x → HandoffWire530
  | .parent a u => producerWire530 a none u.output.val (eventWrite530 x.event u.output)
  | .sibling a u => producerWire530 a (some u.clauseOrdinal) u.output.val (eventWrite530 u.event u.output)

def OriginalRoute530.source {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f} :
    OriginalRoute530 x → RetainedEquation p.old.state
  | .parent a _ | .sibling a _ => eventRow a.event a.origin.outputIndex

def OriginalRoute530.receiver {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f} :
    OriginalRoute530 x → RetainedEquation p.old.state
  | .parent _ u => eventRow x.event u.output
  | .sibling _ u => eventRow u.event u.output

def rowWrite530 {s : State} (r : RetainedEquation s) : Check408.Write :=
  ⟨r.request.occurrence,r.frame.ordinal,r.outputOrdinal.val,r.request.demand.outputs[r.outputOrdinal],
    r.body,Check408.encodeRhs r.rhs⟩

theorem handoff_selects_exact_original_row_pair530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (r : OriginalRoute530 x) :
    r.wire.source = rowWrite530 r.source ∧ r.wire.receiver = rowWrite530 r.receiver := by
  cases r <;> exact ⟨rfl,rfl⟩

def routeRows530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (rs : List (OriginalRoute530 x)) : List (RetainedEquation p.old.state) :=
  rs.flatMap fun r => [r.source,r.receiver]

theorem each_route_has_exactly_the_two_original_ordered_rows530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (rs : List (OriginalRoute530 x)) :
    (routeRows530 rs).map rowWrite530 = (rs.map OriginalRoute530.wire).flatMap
      (fun w => [w.source,w.receiver]) ∧ (routeRows530 rs).length = 2 * rs.length := by
  induction rs with
  | nil => simp [routeRows530]
  | cons r rs ih =>
    obtain ⟨src,dst⟩ := handoff_selects_exact_original_row_pair530 r
    constructor
    · change (r.source :: r.receiver :: routeRows530 rs).map rowWrite530 =
        r.wire.source :: r.wire.receiver :: (rs.map OriginalRoute530.wire).flatMap (fun w => [w.source,w.receiver])
      simp only [List.map_cons,ih.1,src,dst]
    · change (r.source :: r.receiver :: routeRows530 rs).length = 2 * (r::rs).length
      simp only [List.length_cons]
      omega

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
