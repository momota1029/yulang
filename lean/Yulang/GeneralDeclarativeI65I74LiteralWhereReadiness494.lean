import Yulang.GeneralDeclarativeI65I74LiteralWhereFrame494
import Yulang.GeneralDeclarativeWhereProducer321

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeHead320 (byMode Read)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Knows Ready Delayed)
open GeneralDeclarativeWhereProducer321 (Child)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarations (Registry)
open GeneralNominalInspection (Interpretation)
open RetainedFull445 (FullProblem)

theorem literal_tail_variable_is_read_at_each_polarity494 (s : GeneralDeclarativeHead320.State) (binder tail : Nat)
    (mode : Mode) : Read s (literalTailCapture494 binder tail) mode tail (.variable binder) := by
  apply Read.capture <;> rw [literal_tail_capture_keeps_the_same_slot494] <;> exact .refl _

/-- Reading the literal child inputs does not require constructor knowledge.
In particular this proves the same read in both supported restrictions
of a graph where the owner of a constructor is or is not complete. -/
theorem literal_tail_where_has_an_operand_read494 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) (s : GeneralDeclarativeHead320.State) (r : Registry) (interp : Interpretation) :
    Child s r interp (literalTailCapture494 c.binder a.tail)
      (tailRequirement p.old.root.demand.role c.binder c.clause)
      (literalTailWhereQuery494 p a).demand := by
  refine ⟨rfl,.cons ⟨.variable c.binder, rfl,?_,?_,?_⟩ .nil,.nil⟩ <;>
    exact .fact (.structural (literal_tail_variable_is_read_at_each_polarity494 s _ _ _))

theorem original_tail_where_ready_iff_lower_knows494 (p : FullProblem) (a : RawTailNames493)
    {s : GeneralDeclarativeHead320.State} {completed : Nat → Prop} (support : Supported s completed) :
    Ready support (literalTailWhereQuery494 p a).demand ↔
      ∃ tag, Knows (restriction support) a.tail tag := by
  unfold Ready literalTailWhereQuery494
  constructor
  · intro h
    exact h (point a.tail) List.mem_cons_self
  · intro h c got
    cases List.mem_singleton.mp got
    exact h

theorem original_tail_where_delayed_iff_lower_unknown494 (p : FullProblem) (a : RawTailNames493)
    {s : GeneralDeclarativeHead320.State} {completed : Nat → Prop} (support : Supported s completed) :
    Delayed support (literalTailWhereQuery494 p a).demand ↔
      ∀ tag, ¬ Knows (restriction support) a.tail tag := by
  unfold Delayed literalTailWhereQuery494
  constructor
  · rintro ⟨c,got,h⟩
    cases List.mem_singleton.mp got
    exact h
  · intro h
    exact ⟨point a.tail,List.mem_cons_self,h⟩

theorem checked_literal_where_remains_delayed494 {p : FullProblem} {w : OpenWire}
    {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed) :
    Delayed support (literalTailWhereQuery494 p a).demand :=
  checkedOriginalIsolatedTailCandidate493_delays_the_named_lower checked support
    (literalTailWhereQuery494 p a).demand (point a.tail) List.mem_cons_self rfl

/-- A name- and source-faithful potential child can be read without
repairing an isolated lower through selection or issuing a real need. -/
theorem checked_literal_tail_where_reads_but_is_delayed494 {p : FullProblem} {w : OpenWire}
    {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true) (placement : Placement)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed) :
    ∃ f : AuthoredBodyFrame393 p.old.state.core p.old.root,
      OriginalLiteralTailSource494 p a c f.decl ∧ f.ordinal = c.ordinal ∧
      f.input = literalTailCapture494 c.binder a.tail ∧
      f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
      frameWhereKids400 f = [literalTailWhereQuery494 p a] ∧
      Child (restriction support) (authoredRegistry p.old.state.core.current)
        (interpretation p.old.state.core.current.environment.source.snapshot) f.input
        (tailRequirement p.old.root.demand.role c.binder c.clause)
        (literalTailWhereQuery494 p a).demand ∧
      Delayed support (literalTailWhereQuery494 p a).demand := by
  obtain ⟨f,origin,ord,source,written,kids⟩ :=
    checked_literal_tail_where_is_original_at_zero494 checked placement
  refine ⟨f,origin,ord,source,written,kids,?_,checked_literal_where_remains_delayed494 checked support⟩
  rw [source]
  exact literal_tail_where_has_an_operand_read494 p a c _ _ _

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
