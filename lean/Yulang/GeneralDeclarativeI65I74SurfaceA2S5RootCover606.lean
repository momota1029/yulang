import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootGoal606

/-! A faithful singleton quotient for the ordinary comparison class
of the actual root. Every strict arc needs an original structural edge. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)
open Payload
open CommonNominalFullCarrier (Subtype subtype_refl)

def IsOrdinary (x : Endpoint Nat) : Prop :=
  ∃ t, x = .ordinary t

private theorem ordinary_comparison_preserves_form
    {registry : Registry} {m : Assignment550} {a z : Endpoint Nat}
    (ord : IsOrdinary a) (cmp : DeclaredSame registry m a z) : IsOrdinary z := by
  obtain ⟨t,rfl⟩ := ord
  have step := cmp.1
  cases step with | ordinary _ => exact ⟨_,rfl⟩

private theorem ordinary_cannot_have_a_nominal_child
    {registry : Registry} {a z : Endpoint Nat}
    (ord : IsOrdinary a) (native : ActiveNativeChild registry a z) : False := by
  obtain ⟨t,rfl⟩ := ord
  cases native

theorem actual_equal_port_values_supply_declared_ordinary_comparison
    (registry : Registry) (m : Assignment550) {a z : Nat}
    (h : (m a).1 = (m z).1) :
    DeclaredSame registry m (ordinaryPort a) (ordinaryPort z) := by
  constructor
  · apply GeneralDeclarativeWitnessFullIntervals357.ContextDerives.ordinary
    change Subtype (m a).1 (m z).1
    rw [h]
    exact subtype_refl _
  · apply GeneralDeclarativeWitnessFullIntervals357.ContextDerives.ordinary
    change Subtype (m z).1 (m a).1
    rw [h]
    exact subtype_refl _

/-- Relational obligations, not a provided cover or a bit asserted
correct by the caller. They separately encode both edge directions. -/
def SingletonObligations (registry : Registry) (m : Assignment550)
    (extra : Endpoint Nat → Endpoint Nat → Prop) (root : Endpoint Nat) (bit : Bool) : Prop :=
  (∀ a z, extra a z → a = root ∧ IsOrdinary z ∧ DeclaredSame registry m root z ∧ bit = true) ∧
  (bit = true → ∃ z, extra root z ∧ DeclaredSame registry m z root)

def singletonCover (registry : Registry) (m : Assignment550)
    (extra : Endpoint Nat → Endpoint Nat → Prop) (root : Endpoint Nat) (bit : Bool)
    (proof : SingletonObligations registry m extra root bit) :
    FixedModelQuotientCover551 registry m extra 1 where
  support x := IsOrdinary x ∧ EqualityRun551 registry m root x
  key _ := 0
  repr _ := root
  edge _ _ := bit
  same_stays support comp :=
    ⟨ordinary_comparison_preserves_form support.1 comp,
      equality_runs_compose551 support.2 (.cons comp (.nil _))⟩
  strict_stays := by
    intro a z support move
    rcases move with nom | field
    · exact False.elim (ordinary_cannot_have_a_nominal_child support.1 nom)
    · obtain ⟨_,ordinary,comp,_⟩ := proof.1 a z field
      exact ⟨ordinary,.cons comp (.nil _)⟩
  same_key _ _ := rfl
  to_repr evidence := equality_runs_reverse551 evidence.2
  strict_to_edge := by
    intro a z support move
    rcases move with nom | field
    · exact False.elim (ordinary_cannot_have_a_nominal_child support.1 nom)
    · exact (proof.1 a z field).2.2.2
  edge_to_strict := by
    intro _ _ hit
    obtain ⟨z,field,back⟩ := proof.2 hit
    exact ⟨root,z,.nil root,.inr field,.cons back (.nil root)⟩

theorem ordinary_singleton_cover_decides_the_local_declared_strict_return
    {registry : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {root : Endpoint Nat} {bit : Bool} (isOrdinary : IsOrdinary root)
    (arc : SingletonObligations registry m extra root bit) :
    finiteCoverReturn551 (n := 1) (fun _ _ => bit) 0 = true ↔
      DeclaredStrictReturn registry m extra root :=
  computed_cycle_in_a_faithful_finite_cover_is_exact_for_one_model551
    (singletonCover registry m extra root bit arc) root ⟨isOrdinary,.nil root⟩

theorem ordinary_singleton_bit_decides_its_nonempty_self_arc (bit : Bool) :
    finiteCoverReturn551 (n := 1) (fun _ _ => bit) 0 = bit := by
  cases bit <;> decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
