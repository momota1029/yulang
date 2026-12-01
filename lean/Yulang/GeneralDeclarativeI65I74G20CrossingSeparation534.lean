import Yulang.GeneralDeclarativeI65I74NestedInvariantDepth440

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeI65
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Ty Subtype Equivalent nominal subtype_refl subtype_trans)
open CommonNominalFullDemand
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (ContextWellFormed)
open GeneralDeclarativeI65.I72.NestedInvariant440
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

structure TwoDistinctPhysicalOrigins (s : State) (q : Request) (d : GeneralDeclarations.Declaration) where
  argumentOrdinal : Nat
  argument : Capture
  written : Pattern
  originalInput : q.demand.arguments[argumentOrdinal]? = some argument
  originalHead : d.head[argumentOrdinal]? = some written
  window : ModeWindow s argument written
  lowerOrdinal : Nat
  upperOrdinal : Nat
  loAt : s.origins[lowerOrdinal]? = some window.lower
  hiAt : s.origins[upperOrdinal]? = some window.upper
  distinctLogical : argument.lower ≠ argument.upper
  distinctPhysical : window.lower.slot ≠ window.upper.slot
  loIssuer : window.lower.issuer = q.occurrence
  hiIssuer : window.upper.issuer = q.occurrence

theorem independent_endpoint_window_meaning_uses_no_native_center
    {s q d} (seen : TwoDistinctPhysicalOrigins s q d) (m : Model) (fit : Fits s m) :
    WindowMeaning seen.window m ∧ seen.lowerOrdinal ≠ seen.upperOrdinal := by
  refine ⟨mode_window_sound seen.window m fit,?_⟩
  intro alias
  have same := Option.some.inj (seen.loAt.symm.trans (alias ▸ seen.hiAt))
  exact seen.distinctPhysical (congrArg Origin.slot same)

theorem irreconcilable_lower_endpoint_meanings_cannot_share_the_old_exact_value_binder
    {s : State} {m : Model} (fit : Fits s m) {b : Capture}
    {lowerLeft upperLeft lowerRight upperRight : Core.PresenceGeneration.TyTerm Nat}
    (clash : ¬ Equivalent (valueAt m lowerLeft) (valueAt m lowerRight)) :
    ¬ (ValueBind s b lowerLeft upperLeft ∧ ValueBind s b lowerRight upperRight) := by
  rintro ⟨first,last⟩
  have a := (value_binding_sound first m fit).1
  have b := (value_binding_sound last m fit).1
  exact clash ⟨subtype_trans a.1 b.2,subtype_trans b.1 a.2⟩

private theorem boundsAll (t : Ty) : Subtype .bottom t ∧ Subtype t .top := by
  refine ⟨fun _ rank _ _ _ obs _ => probeAt_bottom rank obs,?_⟩
  intro depth rank env demand h obs target
  have p : ProbeAt Common.rowLe rank env .top obs := h obs target
  cases obs <;> cases rank <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]

def missAD : Assignment :=
  fun n => ((if n = 0 then nominal 90 [] else if n = 1 then .top
           else if n = 2 then .bottom else nominal 91 []),Common.rowEmpty)

def missCB : Assignment :=
  fun n => ((if n = 0 then .bottom else if n = 1 then nominal 90 []
           else if n = 2 then nominal 91 [] else .top),Common.rowEmpty)

theorem both_windows_can_fit_separately_when_the_a_to_d_crossing_fails :
    Subtype (missAD 0).1 (missAD 1).1 ∧
    Subtype (missAD 2).1 (missAD 1).1 ∧
    Subtype (missAD 2).1 (missAD 3).1 ∧ ¬ Subtype (missAD 0).1 (missAD 3).1 := by
  refine ⟨(boundsAll _).2,(boundsAll _).1,(boundsAll _).1,?_⟩
  intro impossible
  exact (by decide : ¬ 90 = 91)
    ((CommonNominalFullCarrier.nominal_regular_invariant_exact 90 91 [] []).mp impossible).1

theorem both_windows_can_fit_separately_when_the_c_to_b_crossing_fails :
    Subtype (missCB 0).1 (missCB 1).1 ∧
    Subtype (missCB 0).1 (missCB 3).1 ∧
    Subtype (missCB 2).1 (missCB 3).1 ∧ ¬ Subtype (missCB 2).1 (missCB 1).1 := by
  refine ⟨(boundsAll _).1,(boundsAll _).1,(boundsAll _).2,?_⟩
  intro impossible
  exact (by decide : ¬ 91 = 90)
    ((CommonNominalFullCarrier.nominal_regular_invariant_exact 91 90 [] []).mp impossible).1

theorem either_crossing_omission_is_unsound_at_every_supported_used_prefix
    {table : Registry} {keys : List Nat} (authors : UnaryUsedModes table keys)
    {outer inner : Nat} {p : Parameter} (outerMode : table[outer]? = some [inv])
    (innerMode : table[inner]? = some [p]) (used : validInner p) :
    let left := pointWrap outer (wrapMany keys (nestedInner inner 0 1))
    let right := pointWrap outer (wrapMany keys (nestedInner inner 2 3))
    (¬ (ContextWellFormed table false left ∧ ContextWellFormed table false right ∧
      ContextDerives table missAD false left right)) ∧
    (¬ (ContextWellFormed table false left ∧ ContextWellFormed table false right ∧
      ContextDerives table missCB false left right)) := by
  intro left right
  constructor
  · intro all
    exact both_windows_can_fit_separately_when_the_a_to_d_crossing_fails.2.2.2
      ((arbitrary_used_nominal_prefix_semantic_four_crossings440 authors outerMode innerMode used
        0 1 2 3 missAD).mp all).2.1
  · intro all
    exact both_windows_can_fit_separately_when_the_c_to_b_crossing_fails.2.2.2
      ((arbitrary_used_nominal_prefix_semantic_four_crossings440 authors outerMode innerMode used
        0 1 2 3 missCB).mp all).2.2.1

def crossingWithoutLowerAgreement : Assignment :=
  fun n => ((if n = 0 then nominal 90 [] else if n = 2 then nominal 91 [] else .top),Common.rowEmpty)

theorem all_four_crossings_can_hold_without_agreement_of_the_lower_endpoints :
    Subtype (crossingWithoutLowerAgreement 0).1 (crossingWithoutLowerAgreement 1).1 ∧
    Subtype (crossingWithoutLowerAgreement 0).1 (crossingWithoutLowerAgreement 3).1 ∧
    Subtype (crossingWithoutLowerAgreement 2).1 (crossingWithoutLowerAgreement 1).1 ∧
    Subtype (crossingWithoutLowerAgreement 2).1 (crossingWithoutLowerAgreement 3).1 ∧
    ¬ Equivalent (crossingWithoutLowerAgreement 0).1 (crossingWithoutLowerAgreement 2).1 := by
  refine ⟨(boundsAll _).2,(boundsAll _).2,(boundsAll _).2,(boundsAll _).2,?_⟩
  intro impossible
  exact (by decide : ¬ 90 = 91)
    ((CommonNominalFullCarrier.nominal_regular_invariant_exact 90 91 [] []).mp impossible.1).1

theorem well_typed_nested_comparison_is_not_exact_lower_agreement
    {table : Registry} {keys : List Nat} (authors : UnaryUsedModes table keys)
    {outer inner : Nat} {p : Parameter} (outerMode : table[outer]? = some [inv])
    (innerMode : table[inner]? = some [p]) (used : validInner p) :
    let left := pointWrap outer (wrapMany keys (nestedInner inner 0 1))
    let right := pointWrap outer (wrapMany keys (nestedInner inner 2 3))
    (ContextWellFormed table false left ∧ ContextWellFormed table false right ∧
      ContextDerives table crossingWithoutLowerAgreement false left right) ∧
    ¬ Equivalent (crossingWithoutLowerAgreement 0).1 (crossingWithoutLowerAgreement 2).1 := by
  intro left right
  obtain ⟨ab,ad,cb,cd,notSame⟩ := all_four_crossings_can_hold_without_agreement_of_the_lower_endpoints
  exact ⟨(arbitrary_used_nominal_prefix_semantic_four_crossings440 authors outerMode innerMode used
    0 1 2 3 crossingWithoutLowerAgreement).mpr ⟨ab,ad,cb,cd⟩,notSame⟩

end Yulang.G20OriginalEnd534
