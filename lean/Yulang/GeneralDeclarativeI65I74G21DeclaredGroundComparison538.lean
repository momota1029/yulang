import Yulang.GeneralDeclarativeI65I74G21AllRowsMixedFixture538
import Yulang.GeneralDeclarativeI65I74G21UnusedObservationBoundary537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Parameter Registry Declaration)
open CommonDeclaredNominalVariance (Variance)
open CommonRecursiveNominalIntervals (Endpoint ContextDerives ArgumentRel ContextArgumentsRel
  context_derives_ordinary_exact context_derives_nominal_exact effectiveParameter effectiveVariance childContext)
open Core.PresenceGeneration (Comp)

theorem common_base_demand_distinguishes_every_distinct_ground_scalar538
    (a b : Inference.Base) :
    Common.Subtype (.base a) (.base b) ↔ a = b := by
  constructor
  · intro comp
    have atZero := comp 0
    change CommonFinite.ProducerLe Common.rowLe (.base a) (.base b) at atZero
    have accepts := (CommonFinite.producerLe_iff_probe _ _).mp atZero 0
      ⟨fun _ => .bottom,fun _ => []⟩ (.base b) rfl
    exact accepts
  · rintro rfl
    exact Common.subtype_refl _

theorem ordinary_ground_base_comparison_is_independent_of_assignment538
    (reg : Registry) (m : Nat → Comp Common.model) (ctx : Bool) (a b : Inference.Base) :
    ContextDerives reg m ctx (.ordinary (.base a)) (.ordinary (.base b)) ↔ a = b := by
  rw [context_derives_ordinary_exact]
  exact common_base_demand_distinguishes_every_distinct_ground_scalar538 a b

def DeclaredGroundPair538 (p : Parameter) (a b : GroundColor537) : Prop :=
  a.kind = p.kind ∧ b.kind = p.kind ∧ (p.variance ≠ .unused → a = b)

theorem exact_declared_single_ground_slot_for_both_inherited_contexts538
    (reg : Registry) (m : Nat → Comp Common.model) (ctx : Bool)
    (p : Parameter) (a b : GroundColor537) :
    ArgumentRel (ContextDerives reg m (childContext ctx p)) m (effectiveParameter ctx p)
      (traceGroundPoint537 a) (traceGroundPoint537 b) ↔ DeclaredGroundPair538 p a b := by
  rcases p with ⟨kind,variance⟩
  cases ctx <;> cases kind <;> cases variance <;> cases a <;> cases b <;>
    simp [ArgumentRel,traceGroundPoint537,scalarArgument,effectiveParameter,effectiveVariance,
      DeclaredGroundPair538,GroundColor537.kind,CommonRecursiveNominalIntervals.Bounds.lower,
      CommonRecursiveNominalIntervals.Bounds.upper,ordinary_ground_base_comparison_is_independent_of_assignment538,
      Common.rowLe_refl,eq_comm]

def DeclaredGroundArgs538 : Declaration → List GroundColor537 → List GroundColor537 → Prop
  | [],[],[] => True
  | p::ps,a::as,b::bs => DeclaredGroundPair538 p a b ∧ DeclaredGroundArgs538 ps as bs
  | _,_,_ => False

theorem every_ordered_declared_ground_argument_is_checked_in_both_contexts538
    (reg : Registry) (m : Nat → Comp Common.model) (ctx : Bool)
    (p : Declaration) (a b : List GroundColor537) :
    ContextArgumentsRel (ContextDerives reg m) m ctx p
      (a.map traceGroundPoint537) (b.map traceGroundPoint537) ↔ DeclaredGroundArgs538 p a b := by
  induction p generalizing a b with
  | nil => cases a <;> cases b <;> simp [ContextArgumentsRel,DeclaredGroundArgs538]
  | cons p ps ih => cases a <;> cases b <;>
    simp [ContextArgumentsRel,DeclaredGroundArgs538,ih,exact_declared_single_ground_slot_for_both_inherited_contexts538]

theorem declared_ground_point_comparison_exposes_the_registry_and_exact_used_positions538
    (reg : Registry) (m : Nat → Comp Common.model) (ctx : Bool)
    (key other : Nat) (a b : List GroundColor537) :
    ContextDerives reg m ctx (.nominal key (a.map traceGroundPoint537))
      (.nominal other (b.map traceGroundPoint537)) ↔
      key = other ∧ ∃ decl, reg[key]? = some decl ∧ DeclaredGroundArgs538 decl a b := by
  rw [context_derives_nominal_exact]
  simp [every_ordered_declared_ground_argument_is_checked_in_both_contexts538]

end Yulang.G21OriginalKind535
