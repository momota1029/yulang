import Yulang.GeneralDeclarativeI65I74LiteralWhereCapture494
import Yulang.GeneralDeclarativeI65B6PairedTreeReplay400

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 LiteralWhereEntry frameWhereKids400 children)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEmissionForest322 (Placement)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)

/-- Existing authored-body *data*, not an attested frame choice. The
placement is supplied but no compartment of it is read by the clause. -/
def literalTailFrame494 {p : FullProblem} {a : RawTailNames493} {c : RawTailCandidateClaim493}
    {d : Declaration} (original : OriginalRosterCell485 p c.index (c.ordinal,d))
    (placement : Placement) : AuthoredBodyFrame393 p.old.state.core p.old.root :=
  ⟨c.ordinal,d,original.2.2,List.mem_of_getElem? original.1,placement,literalTailCapture494 c.binder a.tail⟩

theorem writes_do_not_shadow_literal_tail_capture494 {s q}
    (f : AuthoredBodyFrame393 s q) (noOutputBinders : f.decl.outputBinders = [])
    (name : Nat) : f.names.input name = f.input name := by
  simp [AuthoredBodyFrame393.names,GeneralDeclarativeFrameReadback325.sourceNames,
    GeneralDeclarativeProducedNames325.table,GeneralDeclarations.Declaration.outputNames,
    noOutputBinders]

/-- This is the pending candidate's potential query, without creating a
selected event or setting any of the components of a support journal. -/
def literalTailWhereQuery494 (p : FullProblem) (a : RawTailNames493) : GeneralDeclarativeI65.Request :=
  ⟨p.old.root.occurrence ++ [0],⟨p.old.root.demand.role,[point a.tail],[]⟩⟩

theorem literal_tail_frame_reads_exactly_its_one_where494 {p : FullProblem}
    {a : RawTailNames493} {c : RawTailCandidateClaim493} {d : Declaration}
    (original : OriginalRosterCell485 p c.index (c.ordinal,d))
    (shape : TailCandidateLocalShape493 p a c d) (placement : Placement) :
    let f := literalTailFrame494 original placement (a := a)
    f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
    frameWhereKids400 f = [literalTailWhereQuery494 p a] := by
  let f := literalTailFrame494 original placement (a := a)
  have binds : f.decl.outputBinders = [] := shape.2.2.2.2.1
  have clause : f.decl.requirements = [tailRequirement p.old.root.demand.role c.binder c.clause] :=
    shape.2.2.1
  have name := (writes_do_not_shadow_literal_tail_capture494 f binds c.binder).trans
      (literal_tail_capture_at_binder494 c.binder a.tail)
  change f.decl.requirements[0]? = _ ∧ frameWhereKids400 f = _
  refine ⟨by rw [clause]; rfl,?_⟩
  unfold frameWhereKids400 AuthoredBodyFrame393.clauses
  rw [clause]
  simp [AuthoredBodyFrame393.whereFor,GeneralDeclarativeSourceEmission322.demand,
    GeneralDeclarativeSourceEmission322.inputs,GeneralDeclarativeSourceEmission322.useArg,
    GeneralDeclarationPatterns.normalize, tailRequirement,children,literalTailWhereQuery494,name]

theorem checked_literal_tail_where_is_original_at_zero494 {p : FullProblem} {w : OpenWire}
    {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true) (placement : Placement) :
    ∃ f : AuthoredBodyFrame393 p.old.state.core p.old.root,
      OriginalLiteralTailSource494 p a c f.decl ∧
      f.ordinal = c.ordinal ∧ f.input = literalTailCapture494 c.binder a.tail ∧
      f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
      frameWhereKids400 f = [literalTailWhereQuery494 p a] := by
  obtain ⟨raw,_,_,d,slot,shape⟩ := checkedOriginalIsolatedTailCandidate493_sound checked
  have result := literal_tail_frame_reads_exactly_its_one_where494 slot shape placement
  exact ⟨literalTailFrame494 slot placement,⟨slot,shape.2.2.1,literalTailSourceHead494 raw shape⟩,
    rfl,rfl,result⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
