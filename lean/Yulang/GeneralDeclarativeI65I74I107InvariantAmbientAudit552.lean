import Yulang.GeneralDeclarativeI65I74I107QuotientCover551
import Yulang.GeneralDeclarativeI65I74I107ShallowNoReturn550
import Init.Omega

set_option maxHeartbeats 1000000

-- InvariantClosure

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives ContextDerivesArguments)

def invariantValueParameter552 : Parameter := ⟨.value,.invariant⟩

def oneInvariantWindow552 (name : Nat) (lo hi : Endpoint Nat) : Endpoint Nat :=
  .nominal name [.inl (.interval lo hi)]

private theorem within_one_invariant_window552
    {table : Registry} {m : Assignment550} {name : Nat} {a b c d : Endpoint Nat}
    (reg : table[name]? = some [invariantValueParameter552])
    (ab : ContextDerives table m true a b) (cd : ContextDerives table m true c d)
    (ad : ContextDerives table m true a d) (cb : ContextDerives table m true c b) :
    ContextDerives table m false (oneInvariantWindow552 name a b) (oneInvariantWindow552 name c d) :=
  .nominal reg (.cons (.invariantValue ab cd ad cb) (.nil false))

theorem a_point_at_the_lower_boundary_can_move_to_the_whole_invariant_span552
    {table : Registry} {m : Assignment550} {name : Nat} {lo hi : Endpoint Nat}
    (reg : table[name]? = some [invariantValueParameter552])
    (reflLo : ContextDerives table m true lo lo) (step : ContextDerives table m true lo hi) :
    DeclaredSame table m (oneInvariantWindow552 name lo lo) (oneInvariantWindow552 name lo hi) :=
  ⟨within_one_invariant_window552 reg reflLo step step reflLo,
    within_one_invariant_window552 reg step reflLo reflLo step⟩

theorem the_whole_invariant_span_can_move_to_the_upper_boundary_point552
    {table : Registry} {m : Assignment550} {name : Nat} {lo hi : Endpoint Nat}
    (reg : table[name]? = some [invariantValueParameter552])
    (reflHi : ContextDerives table m true hi hi) (step : ContextDerives table m true lo hi) :
    DeclaredSame table m (oneInvariantWindow552 name lo hi) (oneInvariantWindow552 name hi hi) :=
  ⟨within_one_invariant_window552 reg step reflHi step reflHi,
    within_one_invariant_window552 reg reflHi step reflHi step⟩

theorem direct_comparison_of_the_two_invariant_points_requires_the_reverse_comparison552
    {table : Registry} {m : Assignment550} {name : Nat} {lo hi : Endpoint Nat}
    (reg : table[name]? = some [invariantValueParameter552])
    (compare : ContextDerives table m false (oneInvariantWindow552 name lo lo) (oneInvariantWindow552 name hi hi)) :
    ContextDerives table m true hi lo := by
  cases compare with
  | nominal found args =>
    cases Option.some.inj (found.symm.trans reg)
    cases args with
    | cons head rest =>
      cases head with
      | invariantValue _ _ _ back => exact back

/-- The ambient equality-run closure is stronger than a direct invariant
point comparison. This does not decide which reachability relation the language adopts. -/
theorem an_invariant_span_bridges_points_that_do_not_directly_compare552
    {table : Registry} {m : Assignment550} {name : Nat} {lo hi : Endpoint Nat}
    (reg : table[name]? = some [invariantValueParameter552])
    (reflLo : ContextDerives table m true lo lo) (reflHi : ContextDerives table m true hi hi)
    (step : ContextDerives table m true lo hi) (strict : ¬ ContextDerives table m true hi lo) :
    EqualityRun551 table m (oneInvariantWindow552 name lo lo) (oneInvariantWindow552 name hi hi) ∧
      ¬ DeclaredSame table m (oneInvariantWindow552 name lo lo) (oneInvariantWindow552 name hi hi) := by
  exact ⟨.cons (a_point_at_the_lower_boundary_can_move_to_the_whole_invariant_span552 reg reflLo step)
    (.cons (the_whole_invariant_span_can_move_to_the_upper_boundary_point552 reg reflHi step) (.nil _)),
    fun h => strict (direct_comparison_of_the_two_invariant_points_requires_the_reverse_comparison552 reg h.1)⟩

theorem every_ambient_cover_must_keep_the_span_and_coalesce_the_endpoint_classes552
    {table : Registry} {m : Assignment550}
    {extra : Endpoint Nat → Endpoint Nat → Prop} {n name : Nat} {lo hi : Endpoint Nat}
    (cover : FixedModelQuotientCover551 table m extra n)
    (reg : table[name]? = some [invariantValueParameter552])
    (reflLo : ContextDerives table m true lo lo) (reflHi : ContextDerives table m true hi hi)
    (step : ContextDerives table m true lo hi)
    (fromPoint : cover.support (oneInvariantWindow552 name lo lo)) :
    cover.support (oneInvariantWindow552 name lo hi) ∧
      cover.support (oneInvariantWindow552 name hi hi) ∧
      cover.key (oneInvariantWindow552 name lo lo) = cover.key (oneInvariantWindow552 name hi hi) := by
  have first := a_point_at_the_lower_boundary_can_move_to_the_whole_invariant_span552 reg reflLo step
  have second := the_whole_invariant_span_can_move_to_the_upper_boundary_point552 reg reflHi step
  have middle := cover.same_stays fromPoint first
  exact ⟨middle,cover.same_stays middle second,
    (cover.same_key fromPoint first).trans (cover.same_key middle second)⟩

end Yulang.I107FixedGoals550

-- ScopedEndpointPath

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

inductive ScopedEndpointPath552 (included : Endpoint Nat → Prop) (reg : Registry)
    (m : Assignment550) (extra : Endpoint Nat → Endpoint Nat → Prop) :
    Bool → Endpoint Nat → Endpoint Nat → Prop where
  | nil {x} : included x → ScopedEndpointPath552 included reg m extra false x x
  | equiv {x y z strict} : included x → DeclaredSame reg m x y →
      ScopedEndpointPath552 included reg m extra strict y z →
      ScopedEndpointPath552 included reg m extra strict x z
  | structural {x y z strict} : included x → (ActiveNativeChild reg x y ∨ extra x y) →
      ScopedEndpointPath552 included reg m extra strict y z →
      ScopedEndpointPath552 included reg m extra true x z

theorem a_scoped_endpoint_path_is_an_ambient_path552
    {included : Endpoint Nat → Prop} {reg : Registry} {m : Assignment550}
    {extra : Endpoint Nat → Endpoint Nat → Prop} {b x y}
    (p : ScopedEndpointPath552 included reg m extra b x y) :
    DeclaredQuotientPath reg m extra b x y := by
  induction p with
  | nil _ => exact .nil _
  | equiv _ edge _ ih => exact .equiv edge ih
  | structural _ edge _ ih => exact .structural edge ih

theorem an_ambient_path_starting_in_a_closed_original_scope_is_scoped552
    {included : Endpoint Nat → Prop} {reg : Registry} {m : Assignment550}
    {extra : Endpoint Nat → Endpoint Nat → Prop}
    (equalsStay : ∀ {x y}, included x → DeclaredSame reg m x y → included y)
    (strictStay : ∀ {x y}, included x → (ActiveNativeChild reg x y ∨ extra x y) → included y)
    {b x y} (p : DeclaredQuotientPath reg m extra b x y) (start : included x) :
    ScopedEndpointPath552 included reg m extra b x y := by
  induction p with
  | nil _ => exact .nil start
  | equiv edge _ ih => exact .equiv start edge (ih (equalsStay start edge))
  | structural edge _ ih => exact .structural start edge (ih (strictStay start edge))

theorem scoped_paths_ignore_extra_edges_whose_sources_are_not_in_the_scope552
    {included : Endpoint Nat → Prop} {reg : Registry} {m : Assignment550}
    {extra : Endpoint Nat → Endpoint Nat → Prop}
    (noExtra : ∀ {x y}, included x → extra x y → False)
    {b x y} (p : ScopedEndpointPath552 included reg m extra b x y) :
    DeclaredQuotientPath reg m (fun _ _ => False) b x y := by
  induction p with
  | nil _ => exact .nil _
  | equiv _ edge _ ih => exact .equiv edge ih
  | structural started edge _ ih =>
    rcases edge with actual|outside
    · exact .structural (.inl actual) ih
    · exact False.elim (noExtra started outside)

end Yulang.I107FixedGoals550

-- ConcreteSpan

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullDemand

def bottomOrdinary552 : Endpoint Nat := .ordinary .bottom
def topOrdinary552 : Endpoint Nat := .ordinary .top

theorem full_carrier_bottom_is_below_any_endpoint_value552 (x : CommonNominalFullCarrier.Ty) :
    CommonNominalFullCarrier.Subtype .bottom x := by
  intro d
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs _
  change ProbeAt Common.rowLe rank env .bottom obs
  cases rank <;> cases obs <;> simp [ProbeAt,ProbeStep,MaskedProbeStep]

theorem every_endpoint_value_is_below_full_carrier_top552 (x : CommonNominalFullCarrier.Ty) :
    CommonNominalFullCarrier.Subtype x .top := by
  intro d
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs h
  change ProbeAt Common.rowLe rank env .top obs at h
  cases rank <;> cases obs <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]

theorem full_carrier_top_is_not_below_bottom552 :
    ¬ CommonNominalFullCarrier.Subtype .top .bottom := by
  intro h
  let env : Environment Common.Row := ⟨fun _ => .bottom, fun _ => []⟩
  have h' : ProducerLe Common.rowLe .top .bottom := h 0
  have bad := (producerLe_iff_probe _ _).mp h' 0 env (.role 0) (by simp [ProbeAt,ProbeStep,MaskedProbeStep])
  exact bad

theorem ordinary_extreme_endpoints_use_the_actual_kernel_comparison552 (reg : Registry) (m : Assignment550) :
    ContextDerives reg m true bottomOrdinary552 bottomOrdinary552 ∧
    ContextDerives reg m true topOrdinary552 topOrdinary552 ∧
    ContextDerives reg m true bottomOrdinary552 topOrdinary552 ∧
    ¬ ContextDerives reg m true topOrdinary552 bottomOrdinary552 := by
  exact ⟨.ordinary (CommonNominalFullCarrier.subtype_refl _),
    .ordinary (CommonNominalFullCarrier.subtype_refl _),
    .ordinary (full_carrier_bottom_is_below_any_endpoint_value552 _),
    fun h => by cases h with | ordinary d => exact full_carrier_top_is_not_below_bottom552 d⟩

def extremeInvariantTable552 : Registry := [[invariantValueParameter552]]

theorem invariant_same_is_not_transitive_on_real_endpoint_descriptions552 (m : Assignment550) :
    let low := oneInvariantWindow552 0 bottomOrdinary552 bottomOrdinary552
    let span := oneInvariantWindow552 0 bottomOrdinary552 topOrdinary552
    let high := oneInvariantWindow552 0 topOrdinary552 topOrdinary552
    DeclaredSame extremeInvariantTable552 m low span ∧
    DeclaredSame extremeInvariantTable552 m span high ∧
    ¬ DeclaredSame extremeInvariantTable552 m low high := by
  obtain ⟨hl,hh,up,down⟩ := ordinary_extreme_endpoints_use_the_actual_kernel_comparison552 extremeInvariantTable552 m
  exact ⟨a_point_at_the_lower_boundary_can_move_to_the_whole_invariant_span552 rfl hl up,
    the_whole_invariant_span_can_move_to_the_upper_boundary_point552 rfl hh up,
    fun same => down (direct_comparison_of_the_two_invariant_points_requires_the_reverse_comparison552 rfl same.1)⟩

theorem every_well_formed_invariant_window_with_ordinary_bounds_can_move_to_the_same_extreme_span552
    {reg : Registry} {m : Assignment550} {name : Nat} {a b : TyTerm Nat}
    (regAt : reg[name]? = some [invariantValueParameter552])
    (valid : ContextDerives reg m true (.ordinary a) (.ordinary b)) :
    DeclaredSame reg m (oneInvariantWindow552 name (.ordinary a) (.ordinary b))
      (oneInvariantWindow552 name bottomOrdinary552 topOrdinary552) := by
  have botTop := (ordinary_extreme_endpoints_use_the_actual_kernel_comparison552 reg m).2.2.1
  have lower : ContextDerives reg m true bottomOrdinary552 (.ordinary b) :=
    .ordinary (full_carrier_bottom_is_below_any_endpoint_value552 _)
  have upper : ContextDerives reg m true (.ordinary a) topOrdinary552 :=
    .ordinary (every_endpoint_value_is_below_full_carrier_top552 _)
  exact ⟨.nominal regAt (.cons (.invariantValue valid botTop upper lower) (.nil false)),
    .nominal regAt (.cons (.invariantValue botTop valid lower upper) (.nil false))⟩

end Yulang.I107FixedGoals550

-- NoFiniteAmbientCover

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullDemand

theorem an_ordinary_equality_run_never_changes_the_full_carrier_type_class552
    {reg : Registry} {m : Assignment550} {x y : Endpoint Nat}
    (walk : EqualityRun551 reg m x y) :
    ∀ first : TyTerm Nat, x = .ordinary first → ∃ last : TyTerm Nat,
      y = .ordinary last ∧
      CommonNominalFullCarrier.Equivalent
        (first.eval CommonNominalFullCarrier.model m) (last.eval CommonNominalFullCarrier.model m) := by
  induction walk with
  | nil _ =>
    intro first eq
    exact ⟨first,eq,CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  | cons same tail ih =>
    intro first eq
    cases eq
    rcases same with ⟨forward,backward⟩
    cases forward with
    | ordinary le =>
      cases backward with
      | ordinary ge =>
        obtain ⟨last,endPoint,rec⟩ := ih _ rfl
        exact ⟨last,endPoint,CommonNominalFullCarrier.subtype_trans le rec.1,
          CommonNominalFullCarrier.subtype_trans rec.2 ge⟩

def tagTerm552 (i : Nat) : TyTerm Nat := .variant i .top
def tagPoint552 (i : Nat) : Endpoint Nat := .ordinary (tagTerm552 i)

theorem distinct_actual_variant_tags_do_not_share_an_ordinary_equality_run552
    {reg : Registry} {m : Assignment550} {i j : Nat}
    (walk : EqualityRun551 reg m (tagPoint552 i) (tagPoint552 j)) : i = j := by
  obtain ⟨last,actual,sub⟩ := an_ordinary_equality_run_never_changes_the_full_carrier_type_class552 walk (tagTerm552 i) rfl
  have eq := Endpoint.ordinary.inj actual
  subst last
  let env : Environment Common.Row := ⟨fun _ => .bottom, fun _ => [.variant j]⟩
  have q := (producerLe_iff_probe _ _).mp (sub.1 0) 0 env (.role 0)
  have pass := q (by simp [ProbeAt,ProbeStep,MaskedProbeStep,env,tagTerm552,TyTerm.eval,
    CommonNominalFullCarrier.observeTy,CommonNominalFullCarrier.model,CommonNominalFullCarrier.variant,
    CommonNominalSyntax.Layer.evalAt])
  simpa [ProbeAt,ProbeStep,MaskedProbeStep,env,tagTerm552,TyTerm.eval,
    CommonNominalFullCarrier.observeTy,CommonNominalFullCarrier.model,CommonNominalFullCarrier.variant,
    CommonNominalSyntax.Layer.evalAt] using pass

theorem every_actual_variant_tag_is_ambiently_reachable_from_a_well_formed_invariant_ordinary_window552
    {reg : Registry} {m : Assignment550} {name : Nat} {a b : TyTerm Nat}
    {extra : Endpoint Nat → Endpoint Nat → Prop} {n : Nat}
    (cover : FixedModelQuotientCover551 reg m extra n)
    (regAt : reg[name]? = some [invariantValueParameter552])
    (valid : ContextDerives reg m true (.ordinary a) (.ordinary b))
    (atRoot : cover.support (oneInvariantWindow552 name (.ordinary a) (.ordinary b))) (i : Nat) :
    cover.support (tagPoint552 i) := by
  have toSpan := every_well_formed_invariant_window_with_ordinary_bounds_can_move_to_the_same_extreme_span552 regAt valid
  have atSpan := cover.same_stays atRoot toSpan
  have refl : ContextDerives reg m true (tagPoint552 i) (tagPoint552 i) :=
    .ordinary (CommonNominalFullCarrier.subtype_refl _)
  have fromPoint := every_well_formed_invariant_window_with_ordinary_bounds_can_move_to_the_same_extreme_span552 regAt refl
  have atPoint := cover.same_stays atSpan (show DeclaredSame reg m _ _ from ⟨fromPoint.2,fromPoint.1⟩)
  have real : ActiveNativeChild reg (oneInvariantWindow552 name (tagPoint552 i) (tagPoint552 i)) (tagPoint552 i) :=
    ActiveNativeChild.lower (i := 0) (p := invariantValueParameter552)
      (xs := [.inl (.interval (tagPoint552 i) (tagPoint552 i))])
      (a := .interval (tagPoint552 i) (tagPoint552 i)) regAt rfl rfl (by decide) rfl
  exact cover.strict_stays atPoint (.inl real)

theorem a_well_formed_unary_invariant_window_on_ordinary_bounds_has_no_finite_ambient_cover552
    {reg : Registry} {m : Assignment550} {name : Nat} {a b : TyTerm Nat}
    {extra : Endpoint Nat → Endpoint Nat → Prop} {n : Nat}
    (regAt : reg[name]? = some [invariantValueParameter552])
    (valid : ContextDerives reg m true (.ordinary a) (.ordinary b))
    (cover : FixedModelQuotientCover551 reg m extra n)
    (atRoot : cover.support (oneInvariantWindow552 name (.ordinary a) (.ordinary b))) : False := by
  have every := every_actual_variant_tag_is_ambiently_reachable_from_a_well_formed_invariant_ordinary_window552 cover regAt valid atRoot
  let keyOf := fun i : Nat => cover.key (tagPoint552 i)
  have inj : ∀ {i j : Nat}, keyOf i = keyOf j → i = j := by
    intro i j same
    have left := cover.to_repr (every i)
    have right := cover.to_repr (every j)
    change cover.key (tagPoint552 i) = cover.key (tagPoint552 j) at same
    rw [same] at left
    exact distinct_actual_variant_tags_do_not_share_an_ordinary_equality_run552
      (equality_runs_compose551 left (equality_runs_reverse551 right))
  let roster := (List.range (n+1)).map keyOf
  have noDuplicates : roster.Nodup := by
    change ((List.range (n+1)).map keyOf).Nodup
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun distinct h => distinct (inj h)) List.nodup_range
  have impossible := List.Nodup.length_le_of_subset noDuplicates (fun x _ => List.mem_finRange x)
  simp [roster] at impossible
  omega

theorem a_literal_invariant_point_can_move_to_its_degenerate_interval552
    {reg : Registry} {m : Assignment550} {name : Nat} {a : Endpoint Nat}
    (regAt : reg[name]? = some [invariantValueParameter552])
    (well : ContextDerives reg m true a a) :
    DeclaredSame reg m (.nominal name [.inl (.point a)]) (oneInvariantWindow552 name a a) := by
  exact ⟨.nominal regAt (.cons (.invariantValue well well well well) (.nil false)),
    .nominal regAt (.cons (.invariantValue well well well well) (.nil false))⟩

theorem even_a_literal_unary_invariant_point_on_an_ordinary_type_has_no_finite_ambient_cover552
    {reg : Registry} {m : Assignment550} {name n : Nat} {a : TyTerm Nat}
    {extra : Endpoint Nat → Endpoint Nat → Prop}
    (regAt : reg[name]? = some [invariantValueParameter552])
    (cover : FixedModelQuotientCover551 reg m extra n)
    (root : cover.support (.nominal name [.inl (.point (.ordinary a))])) : False := by
  have well : ContextDerives reg m true (.ordinary a) (.ordinary a) :=
    .ordinary (CommonNominalFullCarrier.subtype_refl _)
  exact a_well_formed_unary_invariant_window_on_ordinary_bounds_has_no_finite_ambient_cover552
    regAt well cover (cover.same_stays root (a_literal_invariant_point_can_move_to_its_degenerate_interval552 regAt well))

end Yulang.I107FixedGoals550

-- ScopedReturnControl

namespace Yulang.I107FixedGoals550
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds)

def lowWindow552 : Endpoint Nat := oneInvariantWindow552 0 bottomOrdinary552 bottomOrdinary552
def wideWindow552 : Endpoint Nat := oneInvariantWindow552 0 bottomOrdinary552 topOrdinary552

def twoRecordedEndpoints552 (x : Endpoint Nat) : Prop :=
  x = lowWindow552 ∨ x = bottomOrdinary552

/-- Deliberately supplied as a test edge, not extracted from a language source. -/
def comparisonControlEdge552 (x y : Endpoint Nat) : Prop :=
  x = topOrdinary552 ∧ y = lowWindow552

theorem scope_control_edge_only_starts_at_an_ordinary_node552 (x y : Endpoint Nat)
    (edge : comparisonControlEdge552 x y) : ∃ t, x = .ordinary t := by
  exact ⟨_,edge.1⟩

theorem the_ambient_invariant_span_can_enable_a_strict_return552 (m : Assignment550) :
    DeclaredStrictReturn extremeInvariantTable552 m comparisonControlEdge552 lowWindow552 := by
  have same := (invariant_same_is_not_transitive_on_real_endpoint_descriptions552 m).1
  have drop : ActiveNativeChild extremeInvariantTable552 wideWindow552 topOrdinary552 :=
    ActiveNativeChild.upper (table := extremeInvariantTable552) (key := 0)
      (i := 0) (p := invariantValueParameter552)
      (xs := [.inl (.interval bottomOrdinary552 topOrdinary552)])
      (a := .interval bottomOrdinary552 topOrdinary552) rfl rfl rfl (by decide) rfl
  exact .equiv same (.structural (.inl drop) (.structural (.inr ⟨rfl,rfl⟩) (.nil _)))

private theorem root_children_are_ordinary552 :
    ShallowNative extremeInvariantTable552 lowWindow552 := by
  intro y path
  unfold lowWindow552 oneInvariantWindow552 at path
  cases path with
  | @lower _ i _ _ _ a _ _ _ _ operand =>
    cases i with
    | zero =>
      have e : (Bounds.interval bottomOrdinary552 bottomOrdinary552) = a :=
        Sum.inl.inj (Option.some.inj operand)
      cases e
      exact ⟨_,rfl⟩
    | succ i => simp at operand
  | @upper _ i _ _ _ a _ _ _ _ operand =>
    cases i with
    | zero =>
      have e : (Bounds.interval bottomOrdinary552 bottomOrdinary552) = a :=
        Sum.inl.inj (Option.some.inj operand)
      cases e
      exact ⟨_,rfl⟩
    | succ i => simp at operand

theorem the_same_endpoints_with_only_the_original_two_recorded_nodes_have_no_scoped_return552
    (m : Assignment550) :
    ¬ ScopedEndpointPath552 twoRecordedEndpoints552 extremeInvariantTable552 m
      comparisonControlEdge552 true lowWindow552 lowWindow552 := by
  intro path
  have none : ∀ {x y}, twoRecordedEndpoints552 x → comparisonControlEdge552 x y → False := by
    rintro x y (rfl|rfl) e <;> cases e.1
  have clear := scoped_paths_ignore_extra_edges_whose_sources_are_not_in_the_scope552 none path
  exact (a_shallow_nominal_cannot_return_through_its_declared_quotient_with_no_extra_edges
    (table := extremeInvariantTable552) (m := m) 0 _ root_children_are_ordinary552) clear

end Yulang.I107FixedGoals550
